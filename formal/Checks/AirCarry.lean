import Air.Evidence
import Air.Verify

open Air.Carry

private def sample : Registers := fun r => r
example : (restore (project (save sample))) 69 = 69 := by decide
example : project (save sample) 12001 = 1 := by decide
example : project (save sample) 12000 = 0 := by decide
example : project (save sample) 12070 = 0 := by decide
example : project (save sample) 19 = 0 := by decide

private def fresh : Registers := fun _ => 0
example : july20 (some (project (save (july19 fresh (.decline 0))))) = some 72298 := by decide
example : july20 (some (project (save (july19 fresh .accept)))) = some 83088 := by decide
example : july20 (some (project (save (july19 fresh (.decline 1))))) ≠ some 72298 := by decide
example : july20 none = none := by rfl
example : july20 none ≠ some 83088 := by decide
example : july20 none ≠ some 72298 := by decide
example : july20 (some (write fresh 12019 1)) = some 72298 := by decide
example : july20 (some (write fresh 19 1)) ≠ some 72298 := by decide
example : july20 (some (write fresh 12019 2)) ≠ some 72298 := by decide

private def carried := some (project (save (july19 fresh (.decline 0))))
example : birdEntry none carried = .unverified := by rfl
example : birdEntry (some false) carried = .locked := by rfl
example : birdEntry (some true) none = .admitted none := by rfl

open Steam

private def source : Except String (Array Row) := do
  let json ← Lean.Json.parse (include_str "../Steam/AIR.json")
  (← (← json.getObjVal? "program").getArr?).mapM decodeRow

private def mutated (loc : Loc) (op : Op) :=
  Air.checkEvidence (source.toOption.get!.map fun r => if r.loc == loc then {r with op} else r)

#guard Air.checkEvidence source.toOption.get!
#guard !mutated ⟨"seen163", 1112⟩ (.copy 61 12060)
#guard !mutated ⟨"seen203", 71548⟩ (.branch 19 .eq 1 ⟨"seen203", 71578⟩)
#guard !mutated ⟨"seen190", 192216⟩ (.set 19 0)

open Steam.Reduction
#guard (Air.completion "seen241+415282").eval [(slot 12073, 1)]
#guard !(Air.completion "seen241+415282").eval []
#guard !(Air.completion "seen420+355798").eval [(slot 12076, 1)]
#guard !(Air.completion "early").eval [(slot 12077, 1)]

-- The DREAM exit must satisfy its own postcondition even when the projected
-- bird continuation succeeds. The two chapters start with distinct clear slots.
private def transferCheck (dream bird : Nat) (covered := true) :=
  let rows : Rows := #[⟨"seen241+415282", #[]⟩, ⟨"seen420+355798", #[]⟩]
  let allowed : Post := fun i _ => .lit (i != 0 || covered)
  (compile #[
    ⟨⟨"seen241", 10⟩, .set 12073 dream, 20⟩,
    ⟨⟨"seen241", 415282⟩, .exit, 415290⟩,
    ⟨⟨"seen420", 10⟩, .set 12077 bird, 20⟩,
    ⟨⟨"seen420", 355798⟩, .exit, 355806⟩]).any fun p =>
    check p rows 0 0 [] (Air.chain p rows (atExit rows allowed Air.completion) 1 1 1 #[])

#guard transferCheck 1 1
#guard !transferCheck 0 1
#guard !transferCheck 1 0
#guard !transferCheck 1 1 false

-- A direct bird start also checks the output without needing a DREAM path.
private def directCheck (value : Nat) :=
  (compile #[⟨⟨"seen420", 10⟩, .set 12077 value, 20⟩,
             ⟨⟨"seen420", 355798⟩, .exit, 355806⟩]).any fun p =>
    Air.validate p (fun _ => unrestricted) #[⟨"seen420+355798", #[]⟩] "seen163" 0 0 1

#guard directCheck 1
#guard !directCheck 0

#guard !(Air.completion "seen501+483426").eval [(slot 12075, 1)]
#guard !(Air.completion "seen610+295948").eval [(slot 12076, 1)]
#guard !(Air.completion "seen703+119682").eval [(slot 12074, 1)]
