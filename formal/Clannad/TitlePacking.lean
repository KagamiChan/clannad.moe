import Clannad.TitleGuards

namespace Clannad.TitleGuards

/-- Binary index of pages of fixed-width words. Only the decoded fields,
    not the packing or the generating algorithm, are trusted as input. -/
inductive Pages where
  | leaf (words : Nat)
  | fork (atPage : Nat) (left right : Pages)

def Pages.page : Pages → Nat → Nat
  | .leaf w, _ => w
  | .fork k l r, j => if j < k then l.page j else r.page j

def Pages.word (p : Pages) (width i : Nat) :=
  (p.page (i / 128) >>> ((i % 128) * width)) % (1 <<< width)

def unpackNode (p : Pages) (i : Nat) : Node :=
  let n := p.word 40 i
  ⟨n % 256, (n >>> 8) % 65536, n >>> 24⟩

def unpackRow (p masks : Pages) (i : Nat) : Row :=
  let n := p.word 66 i
  ⟨n % 32768, (n >>> 15) % 4096, (n >>> 27) % 65536, (n >>> 43) % 65536,
    masks.page (n >>> 59)⟩

def unpackRoots (p : Pages) (i : Nat) : List Nat :=
  let n := p.word 165 i
  (List.range 11).map fun j => (n >>> (15*j)) % 32768

def checkRange (p : Nat → Bool) (a b : Nat) := (List.range' a (b-a)).all p

theorem checkedSection {p : Nat → Bool} {a b : Nat} (ok : checkRange p a b = true) :
    ∀ i, a ≤ i → i < b → p i = true :=
  fun i l r => List.all_eq_true.mp ok _ (List.mem_range'_1.mpr ⟨l,by omega⟩)

theorem splitSection {p : Nat → Bool} {a b c : Nat}
    (l : ∀ i, a ≤ i → i < b → p i = true) (r : ∀ i, b ≤ i → i < c → p i = true) :
    ∀ i, a ≤ i → i < c → p i = true := by
  intro i h k
  by_cases lt : i < b
  · exact l i h lt
  · exact r i (by omega) k

end Clannad.TitleGuards
