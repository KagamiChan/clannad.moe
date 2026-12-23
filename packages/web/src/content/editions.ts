import { m } from '../i18n'

export type TextLanguage = 'zh-Hans' | 'en' | 'ja'

type StoreLink = {
  region: string
  url: string
  label?: typeof m.ui_store_steam
}

const prototypePublisher = m.ui_edition_publisher_prototype

export const companions = [
  { title: 'CLANNAD Side Stories', url: 'https://store.steampowered.com/app/420100/CLANNAD_Side_Stories/' },
  { title: 'Tomoyo After ~It’s a Wonderful Life~ English Edition', url: 'https://store.steampowered.com/app/462990/' },
  { title: 'CLANNAD - Original Soundtrack', url: 'https://store.steampowered.com/app/416930/CLANNAD_Original_Soundtrack/' },
] as const

export type Edition = {
  platform: string
  publisher: string | typeof m.ui_store_steam
  releaseDate: string
  textLanguages: readonly TextLanguage[]
  voice: 'ja-full'
  stores: readonly StoreLink[]
  compatNote?: typeof m.ui_store_steam
  officialUrl?: string
}

export const editions = {
  steam: {
    platform: 'Steam',
    publisher: 'Sekai Project',
    releaseDate: '2015-11-23',
    textLanguages: ['zh-Hans', 'en'],
    voice: 'ja-full',
    stores: [
      {
        region: 'global',
        url: 'https://store.steampowered.com/app/324160/CLANNAD/',
        label: m.ui_store_steam,
      },
    ],
  },
  android: {
    platform: 'Android',
    publisher: prototypePublisher,
    releaseDate: '2012-09-18',
    textLanguages: ['ja'],
    voice: 'ja-full',
    stores: [
      {
        region: 'global',
        url: 'https://play.google.com/store/apps/details?id=jp.co.prot.clannad',
        label: m.ui_store_google,
      },
    ],
  },
  switch: {
    platform: 'Nintendo eShop',
    publisher: prototypePublisher,
    releaseDate: '2019-07-04',
    textLanguages: ['ja', 'en'],
    voice: 'ja-full',
    compatNote: m.ui_store_eshop_devices,
    stores: [],
    officialUrl: 'https://www.prot.co.jp/switch/clannad/',
  },
  ps4: {
    platform: 'PS Store',
    publisher: prototypePublisher,
    releaseDate: '2018-06-14',
    textLanguages: ['ja', 'en'],
    voice: 'ja-full',
    compatNote: m.ui_store_ps_devices,
    stores: [],
    officialUrl: 'https://www.prot.co.jp/ps4/clannad/',
  },
} as const satisfies Record<string, Edition>

export type EditionId = keyof typeof editions
