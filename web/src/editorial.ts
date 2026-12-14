import type { Lang } from './language'
import type { EditorialPage } from './public-pages'

export const site = 'CLANNAD.MOE'

export const editorial = {
  'zh-CN': {
    home: [site, '了解 Key 的视觉小说《CLANNAD》，浏览发行时间线、正版购买指南和多语言流程攻略。'],
    timeline: ['发行时间线', '按日期查阅《CLANNAD》游戏各版本的发行记录及动画改编。'],
    staff: ['制作人员与配音阵容', '查阅《CLANNAD》原作、动画、外传、广播剧及漫画的制作人员、声优与主题曲。'],
    buy: ['购买指南', '比较《CLANNAD》的正版游戏版本、支持语言和官方购买渠道。'],
    about: ['关于本站与制作人员', '查阅 2008 年《CLANNAD》攻略本制作人员、翻译署名和 Steam 版剧本验证说明。'],
  },
  en: {
    home: [site, 'Explore Key’s visual novel CLANNAD, its release history, official editions and multilingual walkthrough.'],
    timeline: ['Release timeline', 'Browse the dated releases of CLANNAD game editions and anime adaptations.'],
    staff: ['Staff and cast', 'Find the creators, voice actors and theme songs behind CLANNAD, its anime adaptations, spin-offs, audio dramas and manga.'],
    buy: ['Where to buy', 'Compare official editions of CLANNAD, supported languages and storefronts.'],
    about: ['About the guide and credits', 'Credits for the 2008 CLANNAD guide, its translation and Steam script verification.'],
  },
  ja: {
    home: [site, 'Key のビジュアルノベル『CLANNAD』の作品紹介、発売年表、購入案内、多言語攻略ガイド。'],
    timeline: ['発売年表', '『CLANNAD』の各ゲーム版の発売日とアニメ化の記録を時系列で紹介します。'],
    staff: ['スタッフ・キャスト', '『CLANNAD』の原作ゲーム、アニメ、外伝、ドラマCD、漫画の制作陣とキャスト、主題歌を紹介します。'],
    buy: ['購入案内', '『CLANNAD』の正規版、対応言語、公式ストアを比較できます。'],
    about: ['サイトについて・制作スタッフ', '2008年版『CLANNAD』攻略ガイドの制作スタッフ、翻訳協力者、Steam 版シナリオの検証について。'],
  },
} satisfies Record<Lang, Record<EditorialPage, [string, string]>>
