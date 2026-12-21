import type { SemanticNodeKind } from '@clannad/core/node-schema'

export const saveMenus = ['apr16_0410', 'apr18_0290', 'apr18_0580', 'apr21_0080', 'apr24_0780', 'apr22_0600', 'fujibayashi_0200', 'nagisa_1630', 'fuuko_1450', 'after_story_0430', 'after_story_1680']

export const detailStoryExamples = {
  'choice-menu': [
    ...saveMenus,
    'apr18_0520', 'misae_0060', 'misae_0020',
    'apr22_0850', 'fuuko_0190', 'nagisa_0300', 'apr20_0120', 'fuuko_0660',
  ],
  'choice-option': [
    'after_story_0800', 'apr20_0230', 'apr18_0530', 'apr23_0250', 'misae_0040', 'apr19_0150',
    'fuuko_0410', 'fuuko_0090', 'gunfight_0200', 'sunohara_0590',
  ],
  condition: [
    'fuuko_1690', 'apr21_0371', 'apr21_0530', 'apr21_0560', 'apr18_0200', 'apr18_0770', 'yukine_0160', 'after_story_0550',
    'apr25_0020', 'sunohara_0180', 'after_story_1620', 'kotomi_0650', 'after_story_0460',
    'after_story_0541', 'apr20_0150', 'nagisa_1100', 'apr14_0050',
  ],
  'condition-branch': ['apr21_0540', 'apr21_0550', 'apr21_0570', 'after_story_1170', 'apr24_0250', 'apr18_0780', 'apr19_0180', 'apr26_0100', 'apr24_0530', 'apr24_0650', 'apr17_0310'],
  ending: ['nagisa_2010', 'after_story_1860', 'after_story_1180'],
  event: [
    'apr20_0810', 'apr22_0090', 'after_story_1850', 'after_story_0560', 'nagisa_0290', 'fuuko_0850', 'fuuko_1180',
    'after_story_0010', 'after_story_0030', 'apr14_0110', 'nagisa_0530', 'apr20_0690', 'apr20_0780',
  ],
} satisfies Record<SemanticNodeKind, string[]>

export const cardStoryExamples = {
  SavePoints: saveMenus,
  AllKinds: [
    'apr18_0520', 'apr18_0530', 'apr21_0560', 'apr21_0540', 'after_story_1860',
    'after_story_1180', 'apr20_0810', 'after_story_0560', 'after_story_0010',
  ],
  States: ['apr18_0530'],
  BadgesAndActions: ['gunfight_0200', 'gunfight_0210', 'after_story_0800', 'apr15_0110', 'apr23_0250', 'apr19_0150', 'apr24_0780', 'nagisa_0300', 'fuuko_0410', 'sunohara_0590', 'apr20_0150'],
  DateExit: ['apr14_0110'],
  LongTitle: ['apr14_0050'],
  MisaeCards: ['misae_0060', 'misae_0040'],
  BranchSourceAndSkipped: ['apr21_0530', 'apr21_0550', 'apr21_0290', 'after_story_1170'],
}
