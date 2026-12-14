import type { Lang } from './language'
import type { EditorialPage } from './public-pages'

export const site = 'CLANNAD.MOE'

type EditorialEntry = {
  title: string
  description: string
  cardTitle?: string
  cardSubtitle: string
}

export const editorial: Record<Lang, Record<EditorialPage, EditorialEntry>> = {
  'zh-CN': {
    home: {
      title: site,
      cardTitle: 'CLANNAD',
      cardSubtitle: '防剧透全路线攻略与作品资料',
      description: '陪你按自己的节奏读完《CLANNAD》：默认防剧透的全路线攻略与本地存档核对，附正版购买指南、发行年表与制作人员资料。',
    },
    timeline: {
      title: '发行时间线',
      cardSubtitle: '2004 年以来的游戏、动画与音乐年表',
      description: '按时间梳理《CLANNAD》自 2004 年 PC 初版发售以来的历代移植与重制、动画、原声音乐、广播剧与相关书籍。',
    },
    staff: {
      title: '制作人员与配音阵容',
      cardTitle: '制作人员',
      cardSubtitle: '原作与动画的主创、声优及主题曲',
      description: '汇总《CLANNAD》原作游戏、TV 与剧场版动画、官方外传及《智代 After》的主创、声优与主题曲信息。',
    },
    buy: {
      title: '购买 CLANNAD',
      cardTitle: '购买指南',
      cardSubtitle: 'Steam、Switch、PS4 等正版平台与语言对比',
      description: '对比 Steam、Nintendo Switch、PS4 与 Android 等正版《CLANNAD》的收录语言与版本区别，附官方商店入口。',
    },
    about: {
      title: '关于',
      cardSubtitle: '站点说明与 2008 年原版攻略本致敬档案',
      description: '关于 CLANNAD.MOE 的制作说明，以及 2008 年 KamiKey / KeyFC《CLANNAD Visual Guidebook》制作人员名单与历史归档。',
    },
  },
  en: {
    home: {
      title: site,
      cardTitle: 'CLANNAD',
      cardSubtitle: 'Spoiler Shield walkthrough & archive',
      description: 'Play CLANNAD at your own pace with a Spoiler Shield walkthrough, local PC save checker, buying guide, release timeline, and credits.',
    },
    timeline: {
      title: 'Release timeline',
      cardSubtitle: 'Games, anime, music & print since 2004',
      description: 'Release history of CLANNAD from the 2004 PC original through console and Steam editions, anime, soundtracks, audio dramas, and print.',
    },
    staff: {
      title: 'Staff and cast',
      cardTitle: 'Credits & cast',
      cardSubtitle: 'Creators, voice cast & theme songs',
      description: 'Creators, voice cast, and theme songs for the CLANNAD visual novel, TV anime, film, Side Stories, and Tomoyo After.',
    },
    buy: {
      title: 'Buy CLANNAD',
      cardTitle: 'Where to buy',
      cardSubtitle: 'Steam, Switch, PS4 & Android editions compared',
      description: 'Compare official CLANNAD editions on Steam, Nintendo Switch, PS4, and Android—supported languages and official store links.',
    },
    about: {
      title: 'About',
      cardSubtitle: 'Project notes & 2008 Visual Guidebook archive',
      description: 'About CLANNAD.MOE and the 2008 KamiKey / KeyFC CLANNAD Visual Guidebook credits and historical archive.',
    },
  },
  ja: {
    home: {
      title: site,
      cardTitle: 'CLANNAD',
      cardSubtitle: 'ネタバレ防止の全ルート攻略と作品資料',
      description: '『CLANNAD』を自分のペースで遊ぶための攻略・資料サイト。ネタバレ防止付きの全ルート分岐図やPCセーブ確認、現行版の購入比較、発売年表をまとめています。',
    },
    timeline: {
      title: '発売年表',
      cardSubtitle: '2004年から続くゲーム・アニメ・音楽の歩み',
      description: '2004年のPC初回版から各種移植版、TV・劇場アニメ、サウンドトラック、ドラマCD・書籍まで、『CLANNAD』の展開を年代順にまとめた発売年表です。',
    },
    staff: {
      title: 'スタッフ・キャスト',
      cardSubtitle: '原作・アニメの制作陣、声優、主題歌',
      description: '『CLANNAD』原作ゲーム、TVアニメ、劇場版、公式外伝、『智代アフター』の制作陣・キャスト・主題歌一覧。',
    },
    buy: {
      title: 'CLANNAD を購入',
      cardTitle: '購入ガイド',
      cardSubtitle: 'Steam・Switch・PS4 など現行版の対応言語比較',
      description: 'Steam・Nintendo Switch・PS4・Android など正規版『CLANNAD』の収録言語や違いを比較し、公式ストアへ案内します。',
    },
    about: {
      title: 'このサイトについて',
      cardSubtitle: '制作の記録と 2008 年攻略本へのオマージュ',
      description: 'CLANNAD.MOE の概要と、2008年版『CLANNAD Visual Guidebook』制作スタッフ・当時の記録を収めたページです。',
    },
  },
}
