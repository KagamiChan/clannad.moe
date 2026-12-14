# Kanon offline assessment

**Model checks pass for Steam app 2850310, build 25386434. Independent offline editorial review passed. The [executable](engine.md) distinguishes system data from individual saves.** The [machine report](verification.json) covers the [published graph](graph.json) and the [source model](../../../formal/Steam/Kanon.json). See the [shared evidence boundary](../README.md).

## Diagram review

The [diagram](diagram.json) and [route warnings](opportunities.json) cover 18 groups, 130 hidden joins and warnings at 45 menus. January 19 and 20 share a sheet. The Ayu checklists include only upstream scoring menus.

## Source and coverage

The local archive SHA-256 is `aea74b16f0970c31fca1dbecacb1a5bf698689345342e31acf998d9c3b6f432d`. Two separate extractions agreed byte for byte on the model and localized anchors. The 23 scene and nine event entries contain 81,163 records across 52 opcode kinds. Of these, 78,867 are assumed inert, 412 writes are filtered and 1,884 instructions remain. All 1,214 local jump and guard targets for opcodes 0x00F and 0x113 align to records.

| Evidence | Result |
| --- | --- |
| Static and reachable inventory | 163 menus, 330 options and 11 marked exits. No excluded menu or exit. |
| Fresh start | 161 menus, 326 options, 10 exits. Two menus and Sayuri’s exit require prior clears. |
| Symbolic search with carry | 1,037 observed guard arms, 189 absent arms retained in the model. |
| Guide | 21 sections, 38 conditions, 17 scored menus, 41 indexed events. All option labels match the ordered three-language digests. |
| Executable verification | 614 paths including 42 goal plans, 42 mapped reference cases and 10 supplemental guard traces, plus 160 [event plans](event-goals.json). All reachable options, exits and guard arms have witnesses. |
| Condition evidence | All 76 guide gate arms have indexed witnesses. 41 event predicates are compared with script arms by symbolic search and on every replay. |
| Answer classification | 276 required answers and 2,246 optional answers across the history-specific plans. Deleting a required answer disconnects the goal. Each optional answer has an alternative path to the same exit. |

The 4,337 reduced states preserve future menu and terminal behavior. Retaining the running score splits these into 15,516 states with totals from 0 through 21. The [VM check](../../../formal/Kanon/Verify.lean) covers every reachable state, including those outside the 614 concrete replays. The [guide check](../../../formal/Kanon/Catalog.lean) compares each option gain against the difference between the two state totals. Narrative differences at a merge are recorded in the [option notes](notes.json). The [event index](events.json) identifies optional scenes and supplies recovery instructions for all nine incoming branches of the common Bad Ending. The [reference cases](references.json) use earlier editions. An absent step in a conditional history is omitted only at the mapped clear gates. No comparison here establishes an official Steam route classification.

## History and proof scope

The four `seen050` starts use bit 0 for Nayuki and bit 1 for Mai. Other registers start at zero. See [plans](goals.json) for a path and all required picks per exit. Both histories at `seen166+37308` can enter Makoto’s route. Register 12001 adds the breakfast question at `seen166+86984`. Register 12002 gates `seen248+107036` and Sayuri’s route. Score changes accumulate through the next decision. The January 17 check can be bypassed by the Shiori and Mai histories. The later threshold also needs the Sunday condition.

[Local kernel checks](../../../formal/Kanon/Evidence.lean) cover scores 14/15 and 18/19, the January 18 alternatives, clear reads and writes, and the shopping invitation at `seen180+141946` whose effect survives the next choice. The verifier compares these fragments with the actual retained instructions. Wrong thresholds, inverted guards, erased flags and false shortcuts have negative tests. CLANNAD ordered replay and the shared requirement theorem apply within their respective models.

## Evidence and limits

- The [exit check](../../../formal/Kanon/Verify.lean) covers every path from all four starting histories. Nayuki sets 12001 and Mai sets 12002. Each preserves the other bit and all other returns preserve both. The restart policy assumes these values persist. The executable evidence does not establish which history applies after loading an older slot.
- The default model sets system inputs to zero. Varying the candidate inputs exposes four additional guard arms without adding a menu or exit. Presentation effects, debug entry points and inputs outside decoded text menus are unconfirmed.
- All 163 menus have original notes in three languages. There are 10 reviewed prompt triples and 153 evidence-only predecessors. Reachable-history checks resolve all four locally ambiguous predecessors. Both reachable offsets for `seen120+187676` supply the same prompt in each language. [Anchors](anchors.json) retain the evidence.
- Editorial review covered the chapters and selected local context, including the lunch recovery on Shiori’s route and the extra Makoto scenes. The meaning of every line and every optional scene has not been independently certified. The indexed special events are a selection. No proof identifies the complete set of narrative distinctions.
