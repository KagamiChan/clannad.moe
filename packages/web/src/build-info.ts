const fullSha = typeof __BUILD_SHA__ !== 'undefined' ? __BUILD_SHA__.trim() : ''
export const buildCacheVersion = fullSha || 'dev'
export const shortSha = fullSha ? fullSha.slice(0, 7) : 'dev'
export const commitUrl = /^[0-9a-f]{40}$/i.test(fullSha)
  ? 'https://github.com/KagamiChan/clannad.moe/commit/' + fullSha
  : undefined
export const isoTime = typeof __BUILD_TIME__ !== 'undefined' ? __BUILD_TIME__ : ''
const parsed = new Date(isoTime)
export const displayTime = Number.isNaN(parsed.getTime())
  ? ''
  : parsed.toISOString().slice(0, 16).replace('T', ' ') + ' UTC'
