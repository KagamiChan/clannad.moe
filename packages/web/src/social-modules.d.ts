declare module 'virtual:social-cards' {
  export const brand: string
  const cards: Map<
    string,
    { category: string; title: string; subtitle: string; route?: string; body: string; caption?: string }
  >
  export default cards
}

declare module '*.wasm' {
  const module: WebAssembly.Module
  export default module
}

declare module 'cloudflare:workers' {
  export const env: { ASSETS: { fetch(url: URL): Promise<Response> } }
}
