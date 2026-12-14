# AIR offline assessment

**Model checks pass for Steam app 2983250, build 25389580. Independent offline editorial review passed. The [executable](engine.md) contains all four chapter identifiers. Chapter admission remains conditional.** The [machine report](verification.json) covers the [published graph](graph.json) and the [source model](../../../formal/Steam/AIR.json). See the [shared evidence boundary](../README.md).

## Diagram review

The [diagram](diagram.json) and [route warnings](opportunities.json) cover 10 groups, 86 hidden joins and warnings at 18 menus. The July 18 and 19 sheet keeps the breakfast retry and school destinations distinct. SUMMER and Hatsuzora appear as independent entries in the overview.

## Source and coverage

The local archive SHA-256 is `10823e7b10ebb07829f167ac331a19538ef2cd505d14701becdb61705251fc5f`. Two separate extractions agreed byte for byte on the model and localized anchors. The 26 scene entries contain 155,021 records across 47 opcode kinds. Of these, 134,467 are assumed inert, 18,822 writes are filtered and 1,732 instructions remain. All 997 local jump and guard targets for opcodes 0x00F and 0x113 align to records.

| Evidence | Result |
| --- | --- |
| Static inventory | 124 menus, 266 options and 15 exits, including 12 with adjacent markers. |
| Independent entries | 106 menus, 226 options and 12 exits without the chapter handoff. SUMMER and Hatsuzora have no menus. |
| Symbolic search with carry | 123 menus, 264 options, 15 exits and 848 observed guard arms. The model lists 158 absent arms. |
| Guide | 14 sections, 17 conditions, 43 indexed events. All reachable labels match the ordered three-language digests. |
| Executable verification | 435 paths including 18 goal plans, 10 Standard Edition comparisons and 31 supplemental guard traces, plus 107 [event plans](event-goals.json) across DREAM and the two bird histories. All reachable options, exits and guard arms have witnesses. |
| Condition evidence | All 34 guide gate arms have indexed witnesses. 43 event predicates are compared with script arms by symbolic search and on every replay. |
| Answer classification | 75 required answers and 517 optional answers across the chapter-specific plans. The two bird histories have separate roots. |

The 564 reduced states preserve the menu and exit decisions. The three unmarked early exits are `seen163+10550`, `seen203+255008` and `seen285+77772`. They retain separate [recovery notes](events.json). The [reference cases](references.json) document four spelling changes and edition-specific omissions. SUMMER and Hatsuzora are modeled as conditional entries with empty answer lists.

## Exceptions and proof scope

- At `seen190+102110`, opcode 0x171 at +102268 intervenes before dispatch through register 6001. The three arms jump to +102378, +110094 and +112518. The final fallthrough reaches +102378 only if none of the legal indices matches.
- At `seen230+145892` all three labels coincide in every locale. Preserve the indices. Execution continues to the jump at +154174 without testing the answer. No control-flow distinction was found before overwrite or exit.
- The only excluded menu is `seen233+31358` with two options. A separate raw-record traversal allows both starting values for flag 61 and both arms of other tests. Only 1 reaches `seen233+21712`, where the route to the menu needs the opposite value. The compiled VM checker also rejects visits to the unwitnessed menu on any admitted path through the projected save. This is conditional script evidence. Both checks share the archive reader. The exclusion depends on the admitted entry states.
- [Kernel checks](../../../formal/Air/Carry.lean) cover projection of 12001 through 12069, restoration and the July 19 choice carried into July 20. [Source checks](../../../formal/Air/Evidence.lean) verify all 138 copy operations and the observed branch polarity. Entry `seen163/0` lacks the listening flag. Entry `seen163/1` carries it. Unknown history has neither verdict. DREAM exit `seen241+415282` writes a completion flag and supplies history. It does not select the next chapter.
- The kitchen and card scenes rejoin before the next decision. Their [event bindings](events.json) pair DREAM choices with bird choices and the observed false arms at `seen233+84742` and `seen233+94200`. Replay checks both presence and absence. A shared successor does not imply identical events.

## Evidence and limits

The [chapter checks](../../../formal/Air/Reduction.lean) start with zeroed completion slots and verify the five [exit results](engine.md#script-observations) on every path. All other exits leave those slots at zero, including the three early returns. The bird checks cover both actual DREAM projections and arbitrary projected histories with 12061 zero and 12019 set to the specified bit. Title visibility and the choice of which history to load are external inputs. Varying system inputs exposes nine additional guard arms without adding menus or exits. External input handlers, presentation effects and debug entries remain unconfirmed.

All 123 reachable menus have original notes in three languages. The [anchors](anchors.json) contain 11 reviewed prompt triples, 111 evidence-only predecessors and one history-dependent predecessor. At `seen233+84552`, options 0 and 1 at `seen233+78340` lead to different preceding messages at +84262 and +84396. Their digests and selection bindings are retained. The [notes](notes.json) cover individual option differences and an independent review of selected local scenes. Direct bird plans cover 31 events without the July 19 listening flag and 33 with it. For events with other prerequisites, the plan identifies the relevant DREAM choices separately. Exhaustive narrative equivalence and independent approval of every translation remain open.
