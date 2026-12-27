// Read-only parser for the CLANNAD SiglusEngine and RealLive save files.
//
// The Siglus container layout, LZSS framing and outer XOR table were verified against
// Jirehlov/SiglusSceneScriptUtility 0.5.9, which is released under the Unlicense
// or 0BSD. The field meanings below come from the installed Chinese Steam
// build's own SceneZH.pck sources (_CL_sys01.inc).

import { countOrbs, MAX_ORBS, plannerClearKey, setOrbCount } from './progress-keys.ts'
export {
  countOrbs,
  MAX_ORBS,
  migrateProgress,
  ORB_PROGRESS_PREFIX,
  plannerClearKey,
  setOrbCount,
} from './progress-keys.ts'
import bindings from '../../../data/save-bindings.json' with { type: 'json' }
import catalog from '../../../data/steam-achievements.json' with { type: 'json' }

// Both supported runtimes provide the Encoding API. Keep its contract local to this parser.
declare const TextDecoder: new (
  encoding?: string,
  options?: { fatal: boolean },
) => {
  decode(bytes: Uint8Array): string
}

const SIGLUS_ACHIEVEMENT_FLAG_KEYS = catalog
  .filter((a) => a.kind !== 'target' || a.independent)
  .map((a) => ({ flag: a.flag, key: 'ach:' + a.id }))

export class SaveFormatError extends Error {
  constructor(message: string) {
    super(message)
    this.name = 'SaveFormatError'
  }
}

// Guide-mapped Steam clear and first-award flags. The planner's catalog test
// checks coverage against the section bindings, including the Fuko spend.
// Title mode's promotion to After Story (seen0001.ss:859).
export const AFTER_STORY_CLEAR_FLAGS = bindings.clears.filter((c) => c.unlock).map((c) => c.flag)
export const PLANNER_CLEAR_FLAGS = bindings.clears.map((c) => c.flag)
export const orbKeys = new Set(bindings.clears.filter((c) => c.kind === 'orb').map((c) => plannerClearKey(c.flag)))
export const eventKeys = new Map(bindings.events.map((e) => [e.target, e.key]))
export const replayClear = bindings.clears.find((c) => c.replay)!.flag
export const tapeCounter = bindings.clears.find((c) => c.kind === 'counter')!
export const spend = bindings.clears.find((c) => c.kind === 'spend')!
const spendKey = plannerClearKey(spend.flag)

// A shared clear alone cannot identify the ending. Track manual derivations separately.
const shared = bindings.clears.find((c) => c.endings && c.endings.length > 1)!
export const FUKO_ENDINGS = new Set(shared.endings!)
const fukoClear = plannerClearKey(shared.flag)
const derivedFukoClear = 'derived:' + fukoClear
const steamFlag = (id: string) => catalog.find((a) => a.targetId === id)!.flag

// Nagisa's Good Ending writes these answers at seen6514.ss:725–738.
function schoolAnswers(g: number[]) {
  const { requires, records } = bindings.school
  const validFlag = (i: number) => g[i] === 0 || g[i] === 1
  if (
    g[requires] !== 1 ||
    records.some((r) =>
      r.answers.some((a) => {
        const extra = a as { require?: number[]; absent?: number[] }
        return ![...a.flags, ...(extra.require ?? []), ...(extra.absent ?? [])].every(validFlag)
      }),
    )
  )
    return
  return Object.fromEntries(
    records.map((r) => [
      r.question,
      r.answers.find((a) => {
        const extra = a as { require?: number[]; absent?: number[] }
        return (
          a.flags.some((i) => g[i]) &&
          (extra.require ?? []).every((i) => g[i]) &&
          (extra.absent ?? []).every((i) => !g[i])
        )
      })?.value ?? r.fallback,
    ]),
  )
}

const MAX_UNPACKED = 64 * 1024 * 1024
const TPC = hexToBytes(
  '8be55dc3a1e030440085c074095f5e33c05b8be55dc38b450c85c075148b55ec83c220526a00e8f528010083c40889450c8b45e46a006a005053ff1534b143008b451085c074058b4dec89088a45f084c07578a1e03044008b7de88b750c85c075448b1dd0b0430085ff763781ff000004006a0076438b45f88d55fc5268000004005650ff152cb143006a05ffd3a1e030440081ef0000040081c60000040085c074c58b5df853e8f4fbffff8b450c83c4045f5e5b8be55dc38b55f88d4dfc51575652ff152cb14300ebd88b45e883c020506a00e8472801008b7de88945f48bf0a1e030440083c40885c075568b1dd0b0430085ff764981ff000004006a0076',
)

function hexToBytes(value: string): Uint8Array {
  const out = new Uint8Array(value.length / 2)
  for (let i = 0; i < out.length; i++) out[i] = Number.parseInt(value.slice(i * 2, i * 2 + 2), 16)
  return out
}

function xorTpc(bytes: Uint8Array): Uint8Array {
  const out = new Uint8Array(bytes.length)
  for (let i = 0; i < bytes.length; i++) out[i] = bytes[i] ^ TPC[i % TPC.length]
  return out
}

function unpackLzss(source: Uint8Array): Uint8Array {
  if (source.length < 8) throw new SaveFormatError('Truncated save data.')
  const view = new DataView(source.buffer, source.byteOffset, source.byteLength)
  const originalSize = view.getUint32(4, true)
  if (originalSize === 0) return new Uint8Array()
  if (originalSize > MAX_UNPACKED) throw new SaveFormatError('Save data is too large.')

  const out = new Uint8Array(originalSize)
  let outPos = 0
  let sourcePos = 8
  while (outPos < originalSize) {
    if (sourcePos >= source.length) throw new SaveFormatError('Truncated save data.')
    let flags = source[sourcePos++]
    for (let bit = 0; bit < 8 && outPos < originalSize; bit++) {
      if (flags & 1) {
        if (sourcePos >= source.length) throw new SaveFormatError('Truncated save data.')
        out[outPos++] = source[sourcePos++]
      } else {
        if (sourcePos + 2 > source.length) throw new SaveFormatError('Truncated save data.')
        const token = source[sourcePos] | (source[sourcePos + 1] << 8)
        sourcePos += 2
        const offset = token >> 4
        const length = (token & 0x0f) + 2
        if (offset === 0 || offset > outPos) throw new SaveFormatError('Invalid save data.')
        for (let i = 0; i < length && outPos < originalSize; i++) {
          out[outPos] = out[outPos - offset]
          outPos++
        }
      }
      flags >>= 1
    }
  }
  return out
}

function unpackPayload(blob: Uint8Array, offset: number, size: number): Uint8Array {
  if (size <= 0 || offset < 0 || offset + size > blob.length) {
    throw new SaveFormatError('Truncated save data.')
  }
  return unpackLzss(xorTpc(blob.subarray(offset, offset + size)))
}

class Reader {
  pos = 0
  private readonly bytes: Uint8Array
  private readonly view: DataView
  private readonly decoder = new TextDecoder('utf-16le')

  constructor(bytes: Uint8Array) {
    this.bytes = bytes
    this.view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength)
  }

  get length(): number {
    return this.bytes.length
  }

  private require(size: number) {
    if (size < 0 || this.pos + size > this.bytes.length) {
      throw new SaveFormatError('Truncated save data.')
    }
  }

  u8(): number {
    this.require(1)
    return this.bytes[this.pos++]
  }

  u16(): number {
    this.require(2)
    const value = this.view.getUint16(this.pos, true)
    this.pos += 2
    return value
  }

  raw(start: number, size: number): Uint8Array {
    if (start < 0 || size < 0 || start + size > this.bytes.length) {
      throw new SaveFormatError('Truncated save data.')
    }
    return this.bytes.slice(start, start + size)
  }

  i32(): number {
    this.require(4)
    const value = this.view.getInt32(this.pos, true)
    this.pos += 4
    return value
  }

  u32(): number {
    this.require(4)
    const value = this.view.getUint32(this.pos, true)
    this.pos += 4
    return value
  }

  skip(size: number) {
    this.require(size)
    this.pos += size
  }

  str(end = this.length): string {
    if (this.pos + 4 > end) throw new SaveFormatError('Truncated save string.')
    const length = this.i32()
    if (length < 0 || length > 0x100000 || this.pos + length * 2 > end)
      throw new SaveFormatError('Invalid save string.')
    this.require(length * 2)
    const value = this.decoder.decode(this.bytes.subarray(this.pos, this.pos + length * 2))
    this.pos += length * 2
    return value
  }

  fixedIntList(): number[] {
    const start = this.pos
    const jump = this.i32()
    const count = this.i32()
    if (jump < start + 8 || jump > this.length || count < 0) {
      throw new SaveFormatError('Invalid save array.')
    }
    if (start + 8 + count * 4 > jump) throw new SaveFormatError('Truncated save array.')
    const values = new Array<number>(count)
    for (let i = 0; i < count; i++) values[i] = this.i32()
    this.pos = jump
    return values
  }

  fixedStrList(): string[] {
    const start = this.pos
    const jump = this.i32()
    const count = this.i32()
    if (jump < start + 8 || jump > this.length || count < 0 || count > 0x200000 || start + 8 + count * 4 > jump) {
      throw new SaveFormatError('Invalid save string array.')
    }
    const values = new Array<string>(count)
    for (let i = 0; i < count; i++) values[i] = this.str(jump)
    this.pos = jump
    return values
  }
}

type SaveEngine = 'siglus' | 'reallive'

type GlobalSave = {
  engine: SaveEngine
  kind: 'global'
  G: number[]
}

type LocalSave = {
  engine: SaveEngine
  kind: 'slot'
  savedAt: {
    year: number
    month: number
    day: number
    hour: number
    minute: number
    second: number
    millisecond: number
  }
  title: string
  scene: string
}

type ParsedSave = GlobalSave | LocalSave

export type SaveFactKey = 'orbs' | 'master' | 'hit64' | 'savedAt' | 'title' | 'scene'

export type SaveReport = {
  kind: ParsedSave['kind']
  targetsKnown?: boolean
  slotSectionId?: string
  slotSectionCandidates?: string[]
  facts: { key: SaveFactKey; value: string }[]
  import: {
    inspectOnly: boolean
    orbs?: number
    events: string[]
    eventStates?: { key: string; unlocked: boolean }[]
    schoolHistory?: Record<string, string | null>
    achievements?: { key: string; unlocked: boolean }[]
    targets?: { id: string; cleared: boolean }[]
    clears?: { flag: number; cleared: boolean }[]
  }
}

function isGlobalHeader(blob: Uint8Array): boolean {
  if (blob.length < 12) return false
  const view = new DataView(blob.buffer, blob.byteOffset, blob.byteLength)
  if (view.getInt32(0, true) !== 2 || view.getInt32(4, true) !== 0) return false
  const size = view.getInt32(8, true)
  return size > 0 && size === blob.length - 12
}

function parseGlobal(blob: Uint8Array): GlobalSave {
  const header = new Reader(blob)
  header.i32()
  header.i32()
  const size = header.i32()
  const payload = unpackPayload(blob, 12, size)
  const reader = new Reader(payload)
  reader.skip(8)
  const G = reader.fixedIntList()
  reader.fixedIntList()
  reader.fixedStrList()
  reader.fixedStrList()
  reader.u32()

  const cgStart = reader.pos
  if (cgStart + 12 <= reader.length) {
    const candidate = new DataView(payload.buffer, payload.byteOffset, payload.byteLength)
    const first = candidate.getInt32(cgStart, true)
    const jump = candidate.getInt32(cgStart + 4, true)
    const count = candidate.getInt32(cgStart + 8, true)
    if (first === 0 && cgStart + 12 <= jump && jump <= reader.length && count >= 0 && count <= 200_000) {
      reader.pos = cgStart + 4
    }
  }
  reader.fixedIntList()

  if (reader.pos + 8 <= reader.length) {
    const p = reader.pos
    const candidate = new DataView(payload.buffer, payload.byteOffset, payload.byteLength)
    const jump = candidate.getInt32(p, true)
    const count = candidate.getInt32(p + 4, true)
    if (p + 8 <= jump && jump <= reader.length && count >= 0 && p + 8 + count * 4 <= jump) {
      reader.fixedIntList()
    }
  }

  const chrkoeCount = reader.u32()
  if (chrkoeCount > 100_000) throw new SaveFormatError('Invalid character table.')
  for (let i = 0; i < chrkoeCount; i++) {
    reader.str()
    reader.u8()
  }

  return { kind: 'global', engine: 'siglus', G }
}

type LocalEntry = {
  title: string
  scene: string
}

function readLocalEntry(reader: Reader): LocalEntry {
  for (let i = 0; i < 7; i++) reader.u16()
  reader.str()
  reader.str()
  const title = reader.str()
  reader.str()
  reader.str()
  const streamSize = reader.i32()
  if (streamSize < 0 || reader.pos + streamSize > reader.length) {
    throw new SaveFormatError('Truncated save stream.')
  }
  const stream = new Reader(reader.raw(reader.pos, streamSize))
  reader.pos += streamSize
  const scene = stream.str()
  stream.i32()
  const exSize = reader.i32()
  if (exSize < 0 || reader.pos + exSize > reader.length) {
    throw new SaveFormatError('Truncated save metadata.')
  }
  reader.pos += exSize
  return { title, scene }
}

function isLocalHeader(blob: Uint8Array): boolean {
  if (blob.length < 4652) return false
  const view = new DataView(blob.buffer, blob.byteOffset, blob.byteLength)
  if (view.getInt32(0, true) !== 1 || view.getInt32(4, true) !== 0) return false
  const year = view.getInt32(8, true)
  const month = view.getInt32(12, true)
  const day = view.getInt32(16, true)
  const weekday = view.getInt32(20, true)
  const hour = view.getInt32(24, true)
  const minute = view.getInt32(28, true)
  const second = view.getInt32(32, true)
  const millisecond = view.getInt32(36, true)
  if (
    year < 1970 ||
    year > 2100 ||
    month < 1 ||
    month > 12 ||
    day < 1 ||
    day > 31 ||
    weekday < 0 ||
    weekday > 6 ||
    hour < 0 ||
    hour > 23 ||
    minute < 0 ||
    minute > 59 ||
    second < 0 ||
    second > 59 ||
    millisecond < 0 ||
    millisecond > 999
  ) {
    return false
  }
  const size = view.getInt32(4648, true)
  return size > 0 && size === blob.length - 4652
}

function parseLocal(blob: Uint8Array): LocalSave {
  const reader = new Reader(blob)
  reader.i32()
  reader.i32()
  const savedAt = {
    year: reader.i32(),
    month: reader.i32(),
    day: reader.i32(),
    weekday: reader.i32(),
    hour: reader.i32(),
    minute: reader.i32(),
    second: reader.i32(),
    millisecond: reader.i32(),
  }
  reader.pos = 40
  const decoder = new TextDecoder('utf-16le')
  const strings: string[] = []
  for (let i = 0; i < 7; i++) {
    const end = reader.pos + 512
    const value = decoder.decode(blob.subarray(reader.pos, end))
    const nul = value.indexOf('\u0000')
    strings.push(nul >= 0 ? value.slice(0, nul) : value)
    reader.pos = end
  }
  reader.pos = 4648
  const size = reader.i32()
  const payload = unpackPayload(blob, 4652, size)
  const payloadReader = new Reader(payload)
  const entry = readLocalEntry(payloadReader)
  const selectSaves = payloadReader.i32()
  if (selectSaves < 0 || selectSaves > 10_000) {
    throw new SaveFormatError('Invalid selection table.')
  }
  for (let i = 0; i < selectSaves; i++) readLocalEntry(payloadReader)

  return {
    kind: 'slot',
    engine: 'siglus',
    savedAt: {
      year: savedAt.year,
      month: savedAt.month,
      day: savedAt.day,
      hour: savedAt.hour,
      minute: savedAt.minute,
      second: savedAt.second,
      millisecond: savedAt.millisecond,
    },
    title: entry.title || strings[2],
    scene: entry.scene,
  }
}

function realLiveString(field: Uint8Array): string {
  const end = field.indexOf(0)
  const bytes = end < 0 ? field : field.subarray(0, end)
  try {
    return new TextDecoder('shift-jis', { fatal: true }).decode(bytes)
  } catch {
    return new TextDecoder().decode(bytes)
  }
}

function parseRealLive(blob: Uint8Array): ParsedSave {
  const view = new DataView(blob.buffer, blob.byteOffset, blob.length)
  const u32 = (offset: number) => view.getUint32(offset, true)
  const header = u32(0)
  const magic = String.fromCharCode(...blob.subarray(24, 40))
  const global = magic === 'AVG_GLOBAL_SAVE\0'
  if (
    magic.startsWith('AVG_SYSTEM') ||
    (!global && magic.startsWith('AVG_GLOBAL_SAVE')) ||
    header < (global ? 64 : 512) ||
    header > (global ? 4096 : 8192) ||
    header + 8 > blob.length
  ) {
    throw new SaveFormatError('Unsupported save file.')
  }
  const size = u32(header + 4)
  if (
    u32(header - 12) !== header ||
    u32(header - 8) !== size ||
    size === 0 ||
    u32(header - 4) !== blob.length - header ||
    u32(header) !== blob.length - header
  ) {
    throw new SaveFormatError('Invalid RealLive save sizes.')
  }
  if (global) {
    if (size < 16000) throw new SaveFormatError('Truncated RealLive registers.')
    const reader = new Reader(unpackLzss(blob.subarray(header)))
    return { kind: 'global', engine: 'reallive', G: Array.from({ length: 2000 }, () => reader.i32()) }
  }

  // SYSTEMTIME stores the weekday before the day of the month.
  const [year, month, , day, hour, minute, second, millisecond] = Array.from({ length: 8 }, (_, i) =>
    view.getUint16(8 + 2 * i, true),
  )
  if (
    year < 1990 ||
    year > 2200 ||
    month < 1 ||
    month > 12 ||
    day < 1 ||
    day > 31 ||
    hour > 23 ||
    minute > 59 ||
    second > 59 ||
    millisecond > 999
  ) {
    throw new SaveFormatError('Invalid RealLive timestamp.')
  }
  return {
    kind: 'slot',
    engine: 'reallive',
    savedAt: { year, month, day, hour, minute, second, millisecond },
    title: realLiveString(blob.subarray(156, 412)) || realLiveString(blob.subarray(28, 156)),
    scene: '',
  }
}

export function parseSaveBuffer(input: Uint8Array): ParsedSave {
  const blob = input instanceof Uint8Array ? input : new Uint8Array(input)
  if (blob.length >= 8 && new DataView(blob.buffer, blob.byteOffset).getUint32(4, true) === 10002) {
    return parseRealLive(blob)
  }
  if (isLocalHeader(blob)) return parseLocal(blob)
  if (isGlobalHeader(blob)) return parseGlobal(blob)
  throw new SaveFormatError('Unsupported save file.')
}

function formatSavedAt(save: LocalSave): string {
  const two = (value: number) => String(value).padStart(2, '0')
  return `${String(save.savedAt.year).padStart(4, '0')}-${two(save.savedAt.month)}-${two(
    save.savedAt.day,
  )} ${two(save.savedAt.hour)}:${two(save.savedAt.minute)}`
}

export function describeSave(save: ParsedSave): SaveReport {
  if (save.kind === 'slot') {
    return {
      kind: 'slot',
      ...slotChapter(save),
      facts: [
        { key: 'savedAt', value: formatSavedAt(save) },
        { key: 'title', value: save.title || '—' },
        { key: 'scene', value: save.scene || '—' },
      ],
      import: { inspectOnly: true, events: [] },
    }
  }

  const orbValue = save.G[0]
  const orbs = Number.isInteger(orbValue) && orbValue >= 0 && orbValue <= MAX_ORBS ? orbValue : undefined
  const achievement = (...values: (number | undefined)[]) =>
    values.includes(1) ? true : values.every((value) => value === 0) ? false : undefined
  // RealLive uses G[100..127] for CG and Dangopedia bitmasks.
  const realLive = save.engine === 'reallive'
  const achievements = realLive
    ? undefined
    : SIGLUS_ACHIEVEMENT_FLAG_KEYS.flatMap(({ flag, key }) => {
        const unlocked = achievement(save.G[flag])
        return unlocked === undefined ? [] : [{ key, unlocked }]
      })
  // A verified add-only zero and an unknown flag both omit an import row.
  let targetsKnown = true
  const targets = bindings.targets.flatMap(({ id, both, steam, realLive: pc, addOnly }) => {
    const flags = [...(both ?? []), ...(realLive ? (pc ?? []) : steam ? [steamFlag(id)] : [])]
    if (!flags.length) return []
    if (!flags.every((i) => save.G[i] === 0 || save.G[i] === 1)) {
      targetsKnown = false
      return []
    }
    const cleared = flags.some((i) => save.G[i] === 1)
    return realLive && addOnly && !cleared ? [] : [{ id, cleared }]
  })
  const events: string[] = []
  const eventStates: { key: string; unlocked: boolean }[] = []
  const facts = bindings.events.map(({ target, key, fact, both, realLive: pc, counter }) => {
    const flags = [...(both ?? []), ...(realLive ? (pc ?? []) : [steamFlag(target)])]
    const evidence: (number | undefined)[] = flags.map((i) => save.G[i])
    if (realLive && counter) {
      const score = save.G[counter.flag]
      evidence.push(Number.isInteger(score) && score >= 0 ? Number(score >= counter.minimum) : undefined)
    }
    const unlocked = achievement(...evidence)
    if (unlocked !== undefined) {
      eventStates.push({ key, unlocked })
      if (unlocked) events.push(key)
    }
    return { key: fact as SaveFactKey, value: unlocked === undefined ? '—' : String(unlocked) }
  })
  const clears = bindings.clears.flatMap(({ flag, maximum = 1 }) => {
    const value = save.G[flag]
    return Number.isInteger(value) && value >= 0 && value <= maximum ? [{ flag, cleared: value > 0 }] : []
  })
  return {
    kind: 'global',
    targetsKnown,
    facts: [{ key: 'orbs', value: orbs === undefined ? '—' : String(orbs) }, ...facts],
    import: {
      inspectOnly: false,
      orbs,
      events,
      eventStates,
      clears,
      targets,
      achievements,
      schoolHistory: schoolAnswers(save.G),
    },
  }
}

/**
 * G[0] is the game's current light count, not a lifetime total. It is
 * decremented when an orb is spent (seen6429.ss:414, seen6729.ss:322), tested
 * as light < 11 at seen6800.ss:10667 and light == 13 at seen6801.ss:5055.
 */
export function derivedOrbCount(progress: readonly string[]): number {
  let count = progress.includes(spendKey) ? -1 : 0
  for (const key of orbKeys) if (progress.includes(key)) count++
  return Math.max(0, Math.min(MAX_ORBS, count))
}

export function toggleProgressMark(old: string[], key: string): string[] {
  const next = old.includes(key) ? old.filter((item) => item !== key) : [...old, key]
  if (key === fukoClear) {
    return next.filter((item) => item !== derivedFukoClear && (next.includes(fukoClear) || !FUKO_ENDINGS.has(item)))
  }
  if (FUKO_ENDINGS.has(key)) {
    if (next.includes(key) && !next.includes(fukoClear)) return [...next, fukoClear, derivedFukoClear]
    if (next.includes(derivedFukoClear) && !next.some((item) => FUKO_ENDINGS.has(item))) {
      return next.filter((item) => item !== fukoClear && item !== derivedFukoClear)
    }
    return next
  }
  if (!orbKeys.has(key) && key !== spendKey) return next
  // Preserve an imported balance when the known sources do not account for it.
  if (countOrbs(old) !== derivedOrbCount(old)) return next
  return setOrbCount(next, derivedOrbCount(next))
}

export function isSaveFileName(name: string): boolean {
  return /\.sav$/i.test(name)
}

export type SaveSyncSummary = {
  orbsBefore: number
  orbsAfter?: number
  orbsChanged: boolean
  clearedTotal?: number
  schoolClearsCount?: number
  clearsChanged: boolean
  targetsChanged: boolean
  verifiedTargets: number
  clearedTargetIds: string[]
  addedEvents: string[]
  anyChange: boolean
}

export function summarizeSaveSync(
  before: readonly string[],
  after: readonly string[],
  imported: SaveReport['import'],
  schoolBefore?: Record<string, string | null>,
  schoolAfter = applySchoolHistoryImport(schoolBefore, imported),
): SaveSyncSummary {
  const orbsBefore = countOrbs(before)
  const orbsAfter = imported.orbs
  const orbsChanged = imported.orbs !== undefined && orbsBefore !== orbsAfter
  const beforeClears = new Set(PLANNER_CLEAR_FLAGS.filter((flag) => before.includes(plannerClearKey(flag))))
  const afterClears = new Set(PLANNER_CLEAR_FLAGS.filter((flag) => after.includes(plannerClearKey(flag))))
  const clearsChanged =
    beforeClears.size !== afterClears.size || [...beforeClears].some((flag) => !afterClears.has(flag))
  const verified = new Map(imported.clears?.map(({ flag, cleared }) => [flag, cleared]))
  const total = (flags: number[]) =>
    flags.every((flag) => verified.has(flag)) ? flags.filter((flag) => afterClears.has(flag)).length : undefined
  const clearedTotal = total(PLANNER_CLEAR_FLAGS)
  const schoolClearsCount = total(AFTER_STORY_CLEAR_FLAGS)
  const targetsChanged = Boolean(
    imported.targets?.some(({ id }) => before.includes(id) !== after.includes(id)) ||
    imported.achievements?.some(({ key }) => before.includes(key) !== after.includes(key)),
  )
  const beforeEntries = Object.entries(schoolBefore ?? {})
  const afterEntries = Object.entries(schoolAfter ?? {})
  const schoolChanged =
    beforeEntries.length !== afterEntries.length || afterEntries.some(([id, answer]) => schoolBefore?.[id] !== answer)
  const fukoEndingsChanged = [...FUKO_ENDINGS].some((key) => before.includes(key) !== after.includes(key))
  const eventsChanged = Boolean(imported.eventStates?.some(({ key }) => before.includes(key) !== after.includes(key)))
  const addedEvents = imported.events.filter((event) => !before.includes(event))
  return {
    orbsBefore,
    orbsAfter,
    orbsChanged,
    clearedTotal,
    schoolClearsCount,
    clearsChanged,
    addedEvents,
    targetsChanged,
    verifiedTargets: imported.targets?.length ?? 0,
    clearedTargetIds: imported.targets?.filter((target) => target.cleared).map((target) => target.id) ?? [],
    anyChange:
      targetsChanged ||
      schoolChanged ||
      orbsChanged ||
      clearsChanged ||
      fukoEndingsChanged ||
      eventsChanged ||
      addedEvents.length > 0,
  }
}

export function isFreshSave(report: SaveReport): boolean {
  return (
    report.kind === 'global' &&
    report.import.orbs === 0 &&
    report.import.clears?.length === PLANNER_CLEAR_FLAGS.length &&
    report.targetsKnown === true &&
    (!report.import.achievements || report.import.achievements.length === SIGLUS_ACHIEVEMENT_FLAG_KEYS.length) &&
    !report.import.achievements?.some((entry) => entry.unlocked) &&
    !report.import.targets?.some((entry) => entry.cleared) &&
    report.import.clears.every((entry) => !entry.cleared) &&
    ['master', 'hit64'].every((key) => report.facts.some((fact) => fact.key === key && fact.value === 'false'))
  )
}

export function applySchoolHistoryImport(
  current: Record<string, string | null> | undefined,
  imported: SaveReport['import'],
): Record<string, string | null> | undefined {
  if (imported.inspectOnly) return current
  if (imported.schoolHistory) return imported.schoolHistory
  if (imported.clears?.some((entry) => entry.flag === bindings.school.requires && !entry.cleared)) {
    return undefined
  }
  return current
}

export function applySaveImport(current: string[], imported: SaveReport['import']): string[] {
  // A verified G[0] is the current count, so it replaces the count exactly,
  // including a lower value after the game spends an orb. The extra
  // targets share their completion keys with the chart's visited marks.
  if (imported.inspectOnly) return [...current]
  const knownClears = new Set(imported.clears?.map((entry) => plannerClearKey(entry.flag)))
  if (knownClears.has(fukoClear)) knownClears.add(derivedFukoClear)
  if (imported.clears?.some((entry) => entry.flag === shared.flag && !entry.cleared)) {
    for (const ending of FUKO_ENDINGS) knownClears.add(ending)
  }
  for (const { id } of imported.targets ?? []) knownClears.add(id)
  for (const { key } of imported.achievements ?? []) knownClears.add(key)
  for (const { key } of imported.eventStates ?? []) knownClears.add(key)
  const retained = current.filter((key) => !knownClears.has(key))
  const next = imported.orbs === undefined ? retained : setOrbCount(retained, imported.orbs)
  for (const { flag, cleared } of imported.clears ?? []) {
    if (cleared) next.push(plannerClearKey(flag))
  }
  for (const { id, cleared } of imported.targets ?? []) if (cleared) next.push(id)
  for (const { key, unlocked } of imported.achievements ?? []) if (unlocked) next.push(key)
  for (const { key, unlocked } of imported.eventStates ?? []) {
    if (unlocked && !next.includes(key)) next.push(key)
  }
  for (const event of imported.events) {
    if (!next.includes(event)) next.push(event)
  }
  return next
}

type SchoolHistory = NonNullable<SaveReport['import']['schoolHistory']>
type AnswerChange = { question: string; before: string | null | undefined; after: string | null | undefined }

export type SaveChange = { key: string; conflict: boolean } & (
  | { kind: 'orbs'; before: number; after: number }
  | { kind: 'clear'; flag: number; before: boolean; after: boolean; endings: string[]; answers: AnswerChange[] }
  | { kind: 'target' | 'achievement' | 'event'; after: boolean }
)

// Count player-visible facts, not storage keys. A shared clear owns its
// individual endings; the school clear owns the answers it transfers.
export function saveChanges(
  current: string[],
  school: SchoolHistory | undefined,
  imported: SaveReport['import'],
): SaveChange[] {
  if (imported.inspectOnly) return []
  const next = applySaveImport(current, imported)
  const changes: SaveChange[] = []
  const beforeOrbs = countOrbs(current)
  const afterOrbs = countOrbs(next)
  if (beforeOrbs !== afterOrbs) {
    changes.push({ kind: 'orbs', key: 'orbs', before: beforeOrbs, after: afterOrbs, conflict: false })
  }
  const transferred = applySchoolHistoryImport(school, imported)
  for (const { flag } of imported.clears ?? []) {
    const key = plannerClearKey(flag)
    const before = current.includes(key)
    const after = next.includes(key)
    const endings =
      flag === shared.flag ? [...FUKO_ENDINGS].filter((id) => current.includes(id) && !next.includes(id)) : []
    const answers: AnswerChange[] = []
    if (flag === bindings.school.requires && school !== transferred) {
      for (const question of new Set([...Object.keys(transferred ?? {}), ...Object.keys(school ?? {})])) {
        if (school?.[question] !== transferred?.[question]) {
          answers.push({ question, before: school?.[question], after: transferred?.[question] })
        }
      }
    }
    if (before === after && !endings.length && !answers.length) continue
    const conflict = (before && !after) || endings.length > 0 || answers.some((a) => a.before !== undefined)
    changes.push({ kind: 'clear', key, flag, before, after, endings, answers, conflict })
  }
  function mark(kind: 'event' | 'achievement' | 'target', key: string) {
    const after = next.includes(key)
    if (current.includes(key) !== after) changes.push({ kind, key, after, conflict: !after })
  }
  for (const { id } of imported.targets ?? []) mark('target', id)
  for (const { key } of imported.achievements ?? []) mark('achievement', key)
  for (const { key } of imported.eventStates ?? []) mark('event', key)
  return changes
}

export function reviewedSaveImport(imported: SaveReport['import'], keep: ReadonlySet<string>): SaveReport['import'] {
  return {
    ...imported,
    clears: imported.clears?.filter(({ flag }) => !keep.has(plannerClearKey(flag))),
    schoolHistory: keep.has(plannerClearKey(bindings.school.requires)) ? undefined : imported.schoolHistory,
    targets: imported.targets?.filter(({ id }) => !keep.has(id)),
    achievements: imported.achievements?.filter(({ key }) => !keep.has(key)),
    eventStates: imported.eventStates?.filter(({ key }) => !keep.has(key)),
    events: imported.events.filter((key) => !keep.has(key)),
  }
}

// Steam scriptPoints and scene calls. Character scenes can change chapters
// well before April 26. Keep the audited IDs explicit, including gaps.
const slotScenes = new Map<number, string>()
for (const [section, ids] of Object.entries({
  'public/apr-14': [414],
  'public/apr-15': [415, 2415, 3415, 4415],
  'public/apr-16': [416, 2416, 3416, 6416],
  'public/apr-17': [417, 1417, 2417, 3417, 4417, 6417],
  'public/apr-18': [418, 1418, 2418, 3418, 4418, 5418, 6418],
  'public/apr-19': [419, 2419, 3419, 4419, 5419, 6419],
  'public/apr-20': [420, 555, 6420],
  'public/apr-21': [421, 1001, 1421, 2421, 3421, 5421, 6421],
  'public/apr-22': [422, 1002, 1422, 2422, 3422, 5422, 6422],
  'public/apr-23': [423, 666, 1003, 1423, 2423, 3423, 5423, 6423],
  'public/apr-24': [424, 1004, 2424, 3424, 6424],
  'public/apr-25': [425, 6425],
  'public/apr-26': [426],
  gunfight: [428, 429],
  fuuko: [
    1006, 1008, 1009, 1426, 1427, 1428, 1429, 1430, 1501, 1502, 1503, 1504, 1505, 1506, 1507, 1508, 1511, 1512, 1513,
    1514, 1515, 1516, 1517, 1518,
  ],
  tomoyo: [2425, 2426, 2428, 2430, 2501, 2502, 2503, 2504, 2505, 2506, 2507, 2508, 2509, 2510, 2511, 2513, 2514],
  fujibayashi: [
    3425, 3426, 3428, 3429, 3430, 3501, 3502, 3503, 3504, 3505, 3506, 3507, 3508, 3509, 3510, 3511, 3512, 3513, 3514,
  ],
  kotomi: [
    4420, 4421, 4422, 4423, 4424, 4425, 4426, 4427, 4428, 4429, 4430, 4501, 4502, 4503, 4504, 4505, 4506, 4507, 4508,
    4509, 4510, 4511, 4512, 4513, 4800, 4904, 4999,
  ],
  yukine: [5424, 5425, 5426, 5428, 5430],
  nagisa: [
    6426, 6427, 6428, 6429, 6430, 6444, 6445, 6501, 6502, 6503, 6504, 6505, 6506, 6507, 6508, 6510, 6511, 6512, 6513,
    6514, 6726, 6727, 6728, 6729, 7300,
  ],
  sunohara: [7400],
  misae: [7500],
  kappei: [1005, 7600],
  'after-story': [3001, 6800, 6801, 6802, 6803, 7000, 7100, 7200],
})) {
  for (const id of ids) slotScenes.set(id, section)
}

// Encounters that can occur a day late (seen0416:470, seen0419:388 and
// seen0422:301) or route scenes also visited during common-route April days.
// A shared scene alone cannot distinguish its route or original day from these dates.
const deferredScenes = new Map<number, readonly string[]>([
  [1005, ['public/apr-25']],
  [4415, ['public/apr-16']],
  [4420, ['public/apr-20']],
  [5418, ['public/apr-19']],
  [5421, ['public/apr-22']],
  [6426, ['public/apr-25', 'public/apr-26']],
  [6444, ['public/apr-26']],
  [7100, ['public/apr-20', 'public/apr-21']],
  [7500, ['public/apr-20']],
  [7600, ['public/apr-21', 'public/apr-22', 'public/apr-23', 'public/apr-24']],
])

function slotChapter({ scene, title }: LocalSave) {
  const fallback = slotSectionId(title)
  const route = /^([a-z]+) route$/i.exec(title.normalize('NFKC').trim())?.[1].toLowerCase()
  const candidates = slotSections(scene, fallback ?? route)
  if (candidates.length > 1) return { slotSectionCandidates: candidates }
  const section = candidates[0] ?? fallback
  return section ? { slotSectionId: section } : {}
}

export function slotSections(scene: string, titleSection?: string): string[] {
  const title = scene.normalize('NFKC').trim()
  if (/^after(?:\s+story\b.*)?$/i.test(title)) return ['after-story']
  const id = /^seen(\d{4})(?:\.ss)?$/i.exec(title)
  if (id) {
    const number = Number(id[1])
    const section = slotScenes.get(number)
    if (!section) return []
    const candidates = [section, ...(deferredScenes.get(number) ?? [])]
    return titleSection && candidates.includes(titleSection) ? [titleSection] : candidates
  }
  const day = /^April\s+(1[4-9]|2[0-6])\b/i.exec(title)?.[1] ?? /^4\s*月\s*(1[4-9]|2[0-6])\s*日/.exec(title)?.[1]
  return day ? ['public/apr-' + day] : []
}

export function slotSectionId(scene: string, titleSection?: string) {
  const candidates = slotSections(scene, titleSection)
  return candidates.length === 1 ? candidates[0] : undefined
}

export function parseSaveFolder(files: { name: string; bytes: Uint8Array }[]) {
  let global: SaveReport | undefined
  let globalName: string | undefined
  let hasReadSav = false
  let count = 0
  const slots = []
  for (const { name, bytes } of files) {
    if (!isSaveFileName(name)) continue
    count++
    if (name.toLowerCase() === 'read.sav') {
      hasReadSav = true
      continue
    }
    let parsed
    try {
      parsed = parseSaveBuffer(bytes)
    } catch (error) {
      if (error instanceof SaveFormatError) continue
      throw error
    }
    if (parsed.kind === 'global') {
      if (
        !global ||
        name.toLowerCase() === 'global.sav' ||
        (name.toLowerCase() === 'save999.sav' && globalName?.toLowerCase() !== 'global.sav')
      ) {
        global = describeSave(parsed)
        globalName = name
      }
    } else {
      const t = parsed.savedAt
      slots.push({
        fileName: name,
        savedAt: formatSavedAt(parsed),
        title: parsed.title,
        scene: parsed.scene,
        ...slotChapter(parsed),
        timestamp: Date.UTC(t.year, t.month - 1, t.day, t.hour, t.minute, t.second, t.millisecond),
      })
    }
  }
  if (!global && !slots.length) throw new SaveFormatError('No supported saves.')
  slots.sort((a, b) => b.timestamp - a.timestamp)
  return { global, globalName, slots, count, hasReadSav }
}
