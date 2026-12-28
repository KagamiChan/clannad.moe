// Synthetic Siglus and RealLive save containers shared by the save checks. No game data
// is included.
const TPC = Uint8Array.from(
  Buffer.from(
    '8be55dc3a1e030440085c074095f5e33c05b8be55dc38b450c85c075148b55ec83c220526a00e8f528010083c40889450c8b45e46a006a005053ff1534b143008b451085c074058b4dec89088a45f084c07578a1e03044008b7de88b750c85c075448b1dd0b0430085ff763781ff000004006a0076438b45f88d55fc5268000004005650ff152cb143006a05ffd3a1e030440081ef0000040081c60000040085c074c58b5df853e8f4fbffff8b450c83c4045f5e5b8be55dc38b55f88d4dfc51575652ff152cb14300ebd88b45e883c020506a00e8472801008b7de88945f48bf0a1e030440083c40885c075568b1dd0b0430085ff764981ff000004006a0076',
    'hex',
  ),
)

function concat(parts: Uint8Array[]): Uint8Array {
  const size = parts.reduce((total, part) => total + part.length, 0)
  const out = new Uint8Array(size)
  let offset = 0
  for (const part of parts) {
    out.set(part, offset)
    offset += part.length
  }
  return out
}

function i32(value: number): Uint8Array {
  const out = new Uint8Array(4)
  new DataView(out.buffer).setInt32(0, value, true)
  return out
}

function u32(value: number): Uint8Array {
  const out = new Uint8Array(4)
  new DataView(out.buffer).setUint32(0, value, true)
  return out
}

function fixedList(values: number[], start: number): Uint8Array {
  const out = new Uint8Array(8 + values.length * 4)
  const view = new DataView(out.buffer)
  view.setInt32(0, start + out.length, true)
  view.setInt32(4, values.length, true)
  values.forEach((value, index) => view.setInt32(8 + index * 4, value, true))
  return out
}

function emptyStringList(start: number): Uint8Array {
  return concat([i32(start + 8), i32(0)])
}

function literalLzss(data: Uint8Array): Uint8Array {
  const header = new Uint8Array(8)
  const view = new DataView(header.buffer)
  view.setUint32(0, 0, true)
  view.setUint32(4, data.length, true)
  const out = [header]
  for (let offset = 0; offset < data.length; offset += 8) {
    const chunk = data.subarray(offset, offset + 8)
    const flags = new Uint8Array(1 + chunk.length)
    flags[0] = (1 << chunk.length) - 1
    flags.set(chunk, 1)
    out.push(flags)
  }
  return concat(out)
}

export function syntheticGlobal(G: number[]): Uint8Array {
  const leading64 = new Uint8Array(8).fill(0xff)
  leading64[7] = 0x7f
  const gStart = 8
  const zStart = gStart + 8 + G.length * 4
  const messageStart = zStart + 8
  const nameStart = messageStart + 8
  const cgStart = nameStart + 8 + 4
  const payload = concat([
    leading64,
    fixedList(G, gStart),
    fixedList([], zStart),
    emptyStringList(messageStart),
    emptyStringList(nameStart),
    u32(0),
    fixedList([], cgStart),
    u32(0),
  ])
  const packed = literalLzss(payload).map((byte, index) => byte ^ TPC[index % TPC.length])
  const header = new Uint8Array(12)
  const view = new DataView(header.buffer)
  view.setInt32(0, 2, true)
  view.setInt32(4, 0, true)
  view.setInt32(8, packed.length, true)
  return concat([header, packed])
}

function string(value: string): Uint8Array {
  return concat([i32(value.length), Buffer.from(value, 'utf16le')])
}

/** Two opaque fields can vary without changing the reported slot metadata. */
export function syntheticSlot(
  slotWord = 0,
  streamWord = 0,
  scene = 'seen2424',
  title = 'Synthetic checkpoint',
): Uint8Array {
  const stream = concat([string(scene), i32(streamWord)])
  const payload = concat([
    new Uint8Array(14),
    string(''),
    string(''),
    string(title),
    string(''),
    string(''),
    i32(stream.length),
    stream,
    i32(0), // Additional entry metadata.
    i32(0), // Selection saves.
  ])
  const packed = literalLzss(payload).map((byte, index) => byte ^ TPC[index % TPC.length])
  const header = new Uint8Array(4652)
  const view = new DataView(header.buffer)
  const timestamp = [1, 0, 2026, 12, 11, 5, 16, 15, 0, 0]
  timestamp.forEach((value, index) => view.setInt32(index * 4, value, true))
  view.setInt32(40 + 7 * 512, slotWord, true)
  view.setInt32(4648, packed.length, true)
  return concat([header, packed])
}

function realLiveContainer(header: number, packed: Uint8Array, minute = 10) {
  const bytes = concat([new Uint8Array(header), packed])
  const view = new DataView(bytes.buffer)
  view.setUint32(0, header, true)
  view.setUint32(4, 10002, true)
  const time = [2026, 12, 0, 13, 10, minute, 56, 354]
  time.forEach((value, i) => view.setUint16(8 + 2 * i, value, true))
  view.setUint32(header - 12, header, true)
  view.setUint32(header - 8, view.getUint32(header + 4, true), true)
  view.setUint32(header - 4, packed.length, true)
  view.setUint32(header, packed.length, true)
  return bytes
}

export function makeRealLiveGlobalSave(fields: Record<number, number> = {}) {
  const payload = new Uint8Array(16000)
  const view = new DataView(payload.buffer)
  for (const [i, value] of Object.entries(fields)) view.setInt32(Number(i) * 4, value, true)
  const bytes = realLiveContainer(164, literalLzss(payload))
  bytes.set(Buffer.from('AVG_GLOBAL_SAVE\0'), 24)
  return bytes
}

export function makeRealLiveSlotSave(title = Buffer.from('April 16 (Wed.)'), minute = 10) {
  // Deliberately omit the compressed body. Only the framing is inspected.
  const bytes = realLiveContainer(2024, concat([u32(8), u32(2500000)]), minute)
  bytes.set(Buffer.from('CLANNAD [English HD Edition]'), 28)
  bytes.set(title, 156)
  return bytes
}

export function makeRealLiveSystemSave() {
  const bytes = makeRealLiveSlotSave()
  bytes.set(Buffer.from('AVG_SYSTEM_SAVE\0'), 24)
  return bytes
}

export const fullOrbs = Array.from({ length: 13 }, (_, index) => 'orb:' + (index + 1))
export const ids = ['after_story_1860', 'gunfight_0760', 'fujibayashi_0490', 'apr23_0560']
export const off = ids.map((id) => ({ id, cleared: false }))
export const negative = {
  nagisa_1780: 'nagisa_1800',
  apr20_0210: null,
  apr22_0180: 'apr22_0200',
  nagisa_0520: null,
  apr22_0310: 'apr22_0330',
  apr23_1100: 'apr23_1120',
  nagisa_0110: null,
  nagisa_0930: null,
  nagisa_1250: null,
  nagisa_1280: null,
}
export const positive = {
  nagisa_1780: 'nagisa_1790',
  apr20_0210: 'apr20_0220',
  apr22_0180: 'apr22_0190',
  nagisa_0520: 'nagisa_0520',
  apr22_0310: 'apr22_0320',
  apr23_1100: 'apr23_1110',
  nagisa_0110: 'nagisa_0120',
  nagisa_0930: 'nagisa_0930',
  nagisa_1250: null,
  nagisa_1280: 'nagisa_1280',
}
export const steamFlags = [101, 102, 114, 115, 116, 120, 121]
export const steamKeys = [
  'ach:ACH_PROLOGUE',
  'ach:ACH_SCENARIO_CLEAR',
  'ach:ACH_FIRST_LIGHT',
  'ach:ACH_ALL_LIGHTS',
  'ach:ACH_TRUE_END',
  'ach:ACH_GAMEBOOK',
  'ach:ACH_JET_SAITOU',
]
export const locked = steamKeys.map((key) => ({ key, unlocked: false }))
