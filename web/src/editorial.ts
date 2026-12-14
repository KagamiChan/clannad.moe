import type { Lang } from './language'
import type { EditorialPage } from './public-pages'

export const site = 'CLANNAD.MOE'

export const editorial = {
  'zh-CN': {
    home: [site, '《CLANNAD》中英日三语爱好者资料站，收录交互式流程图攻略、发行时间线、制作人员与正版购买信息。'],
    timeline: ['发行时间线', '《CLANNAD》自 2004 年起各游戏版本、动画、广播剧、原声带及衍生作品的发行年表。'],
    staff: ['制作人员与配音阵容', '《CLANNAD》原作游戏、电视动画、剧场版、官方外传与智代 After 的主创、声优及主题曲信息。'],
    buy: ['购买 CLANNAD', 'Steam、Nintendo Switch、PS4 与 Android 等正版《CLANNAD》的版本差异、支持语言及商店入口。'],
    about: ['关于', 'CLANNAD.MOE 项目说明、2008 年原版《CLANNAD Visual Guidebook》制作人员名单与历史归档。'],
  },
  en: {
    home: [site, 'A trilingual CLANNAD fan site with an interactive flowchart walkthrough, release timeline, staff credits, and where to buy.'],
    timeline: ['Release timeline', 'Chronological releases for CLANNAD since 2004, spanning game ports, anime, soundtracks, audio dramas, and print.'],
    staff: ['Staff and cast', 'Creators, voice cast, and theme songs for the CLANNAD visual novel, TV anime, film, side stories, and Tomoyo After.'],
    buy: ['Buy CLANNAD', 'Official CLANNAD editions on Steam, Nintendo Switch, PS4, and Android—supported languages and store links.'],
    about: ['About', 'About CLANNAD.MOE, the 2008 CLANNAD Visual Guidebook credits, and historical archive notes.'],
  },
  ja: {
    home: [site, '『CLANNAD』の多言語ファンサイト。インタラクティブなフローチャート攻略、発売年表、スタッフ・キャスト、購入案内を収録。'],
    timeline: ['発売年表', '2004年からの『CLANNAD』各ゲーム移植版、アニメ、サウンドトラック、ドラマCD・書籍の発売年表。'],
    staff: ['スタッフ・キャスト', '『CLANNAD』原作ゲーム、TVアニメ、劇場版、公式外伝、智代アフターの制作陣・キャスト・主題歌一覧。'],
    buy: ['CLANNAD を購入', 'Steam・Nintendo Switch・PS4・Android など正規版『CLANNAD』の収録言語と公式ストア案内。'],
    about: ['このサイトについて', 'CLANNAD.MOE の概要、2008年版『CLANNAD Visual Guidebook』制作スタッフと当時の記録。'],
  },
} satisfies Record<Lang, Record<EditorialPage, [string, string]>>
