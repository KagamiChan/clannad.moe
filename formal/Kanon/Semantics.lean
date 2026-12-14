import Steam.Source

namespace Kanon
open Steam

def start (nayuki mai : Bool) : State :=
  ⟨⟨"seen050", 0⟩, fun k =>
    if k = 12001 then nayuki.toNat else if k = 12002 then mai.toNat else 0, []⟩

/-- Model assumption on restart after an exit. No slot reload is modeled. -/
def restart (s : State) : State :=
  ⟨⟨"seen050", 0⟩, fun k => if k = 12001 ∨ k = 12002 then s.regs k else 0, []⟩

end Kanon
