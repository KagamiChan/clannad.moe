declare module 'virtual:guide-planner-data.js' {
  const data: import('./planner-types').PlannerData
  export default data
}

declare module 'virtual:guide-skip-paths.js' {
  const paths: Record<string, import('./skip-causes').SkipPaths>
  export default paths
}
