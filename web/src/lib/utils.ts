import { clsx, type ClassValue } from 'clsx'
import { twMerge } from 'tailwind-merge'

export function cn(...inputs: ClassValue[]) {
  return twMerge(clsx(inputs))
}

export function isImeKey(event: KeyboardEvent) {
  // WebKit can end composition before the confirming keydown, which still reports 229.
  return event.isComposing || event.key === 'Process' || event.keyCode === 229
}
