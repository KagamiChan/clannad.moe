import path from 'node:path'
import { paraglideVitePlugin } from '@inlang/paraglide-js'

export function guideParaglide(webRoot: string) {
  return paraglideVitePlugin({
    project: path.resolve(webRoot, 'project.inlang'),
    outdir: path.resolve(webRoot, 'src/paraglide'),
    outputStructure: 'locale-modules',
    strategy: ['baseLocale'],
    emitTsDeclarations: true,
  })
}
