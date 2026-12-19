declare module 'virtual:guide-search-*.js' {
  const index: import('./search-types').SearchIndex
  export default index
}

declare module 'virtual:node-index-*.js' {
  const index: Record<string, { sectionId: string; text: string }>
  export default index
}
