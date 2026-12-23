import type { MDXComponents } from 'mdx/types'
import type { ComponentProps } from 'react'

const logos = import.meta.glob<string>('../assets/guidebook/Ori/Misc/Misc_Logo_*.png', {
  query: '?url',
  import: 'default',
  eager: true,
})

function AboutImage({ src, className, ...props }: ComponentProps<'img'>) {
  const logo = src ? logos[src] : undefined
  return (
    <img
      {...props}
      src={logo ?? src}
      className={className ?? (logo ? 'mb-1 inline-block h-7 w-auto align-bottom' : undefined)}
    />
  )
}

export const aboutMdxComponents = {
  img: AboutImage,
} satisfies MDXComponents
