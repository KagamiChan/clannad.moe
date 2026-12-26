import Clannad.KleeneLoop

namespace Clannad.KleeneLoop.MenuCycles

/-! A component is described by instruction ranges, independently of the
caller stack. The same certificate therefore covers both copies of each
of the three shared subroutines. Ranges are inclusive. -/

structure Region where
  site : Cursor
  spans : List (Nat × Nat)
  flags : List Nat

def regions : List Region := [
  ⟨⟨4418,242⟩, [(229,238),(241,243),(245,247),(250,266),(269,273)], [406,407]⟩,
  ⟨⟨555,5⟩, [(0,124),(146,148)], []⟩,
  ⟨⟨1003,31⟩, [(30,35)], []⟩,
  ⟨⟨1004,113⟩, [(111,117),(164,165),(181,181),(222,222),(257,259)], [111]⟩,
  ⟨⟨1005,41⟩, [(39,45),(92,93),(109,109),(150,150),(185,187),(189,190),
    (258,258),(332,334)], [112]⟩,
  ⟨⟨1006,12⟩, [(10,16),(71,72),(100,100),(150,150),(193,195),(197,213)], [113,116,117]⟩,
  ⟨⟨1008,3⟩, [(1,7),(39,73)], [114,119,120,122]⟩,
  ⟨⟨1009,13⟩, [(12,17),(58,58),(119,126)], []⟩,
  ⟨⟨1503,385⟩, [(384,386),(390,401),(405,405),(409,409)], [800]⟩,
  ⟨⟨1503,420⟩, [(419,421),(437,448),(450,450),(452,452)], [800]⟩,
  ⟨⟨6428,249⟩, [(159,159),(249,520),(552,629),(688,850),(874,1059),(1071,1090),
    (1092,1140),(1168,1198),(1329,1329),(1340,1347)], [25,822,823,824,825]⟩,
  ⟨⟨7400,57⟩, [(56,62),(121,125),(216,228),(355,360),(457,462),(573,606),
    (608,609),(611,612),(614,615)], [621]⟩]

def ports (r : Region) : List Cursor :=
  let main := r.spans.flatMap fun (lo,hi) =>
    (List.range' lo (hi+1-lo)).map fun pc => Cursor.mk r.site.scene pc
  if r.site.scene == 6428 then
    main ++ ([6,7,8,9,10,11,12,14,15,37,38,39,40,41,42,43].map (Cursor.mk 9071))
  else if 1003 ≤ r.site.scene && r.site.scene ≤ 1009 then ⟨9070,0⟩ :: main
  else main

/-- Place the loop prelude after the body. Three out-of-line conditional
arms in 7400 are placed immediately before their join points. -/
private def weight (r : Region) (c : Cursor) : Nat :=
  let i := c.pc
  if c.scene == 9070 then 1
  else if c.scene == 9071 then if i ≤ 10 then 60-i else if i ≤ 12 then 1 else 46-i
  else if i == r.site.pc then 0
  else if i < r.site.pc then 600-i
  else if c.scene == 7400 && 608 ≤ i then
    if i == 610 || i == 613 then 0 else
    if i ≤ 609 then (1400-604)*100 + (610-i)
    else if i ≤ 612 then (1400-458)*100 + (613-i)
    else (1400-357)*100 + (616-i)
  else (1400-i)*100

private def drops (r : Region) (c : Cursor) (op : Op) : Bool :=
  let w := weight r c
  let atPc := fun i => weight r ⟨c.scene,i⟩
  let next := atPc (c.pc+1)
  if c == r.site then op matches .menu ..
  else match op with
    | .test _ dest => max next (atPc dest) < w
    | .go dest => atPc dest < w
    | .call id dest => weight r ⟨id,dest⟩ + next < w
    | .ret => 0 < w
    | .jump .. | .returnmenu => false
    | _ => next < w

def rank (r : Region) (s : State) :=
  (s.cursor.map (weight r)).getD 0 + (s.stack.map (weight r)).sum

def header (r : Region) (s : State) := s.cursor == some r.site
def Inside (r : Region) (s : State) := ∃ c ∈ ports r, s.cursor = some c
def Edge (p : Program) (r : Region) (s t : State) :=
  Inside r s ∧ Step p s t ∧ Inside r t

private def writes (r : Region) : Op → Bool
  | .menu k _ => k == ⟨.f,1089⟩
  | .set k e =>
    (r.flags.contains k.index && k.bank == .f &&
      (e == .lit 1 || (r.site.scene == 7400 && e == .lit 2) ||
        (r.site.scene == 1503 && e == .bin .add (.read k) (.lit 1)))) ||
    (r.site.scene == 6428 && k.bank == .f && 1121 ≤ k.index && k.index ≤ 1124)
  | .dialog .. | .nameCheck .. => false
  | _ => true

variable {p : Program} {r : Region} {s t : State}

/- Global condensation certificate. Collapse each cyclic component to one
level above its exits. Elsewhere take the max of successor levels, adding
one at inputs and summing callee and continuation at calls. The untrusted
table stores (exclusive end PC, level) runs, with an implicit zero suffix.
Only the checked inequalities matter, not minimality or the SCC algorithm. -/
private def bands (id : Nat) : List (Nat × Nat) :=
  bif Nat.ble 3502 id then
    bif Nat.ble 6418 id then
      bif Nat.ble 6507 id then
        bif Nat.ble 6729 id then
          bif Nat.ble 7000 id then
            bif id == 7000 then [(444,1)] else
            bif id == 7100 then [(26,2),(27,1),(30,0),(97,1),(568,0),(575,4),(583,0),(598,4),(601,3),(611,0),(627,3),(628,2),(634,0),(940,2),(941,1),(949,0),(1083,1)] else
            bif id == 7200 then [(352,2),(476,1)] else
            bif id == 7400 then [(63,2),(121,1),(126,2),(216,1),(229,2),(355,1),(361,2),(457,1),(463,2),(573,1),(607,2),(608,1),(610,2),(611,1),(613,2),(614,1),(616,2),(3789,1)] else
            bif id == 7500 then [(233,1),(293,0),(417,3),(420,2),(423,1),(440,0),(443,1),(459,0),(463,1),(478,0),(481,2),(484,1),(500,0),(503,1),(519,0),(523,1),(538,0),(542,2),(545,1),(560,0),(563,1),(578,0),(581,1)] else
            bif id == 7600 then [(24,2),(89,1),(539,0),(1167,1)] else
            []
          else
            bif id == 6729 then [(8,24),(12,23),(170,24),(173,23),(448,24),(657,23)] else
            bif id == 6800 then [(1361,28),(1725,27),(1726,26),(1752,25),(1758,26),(2156,25),(2334,24),(2620,23),(2769,22),(2774,21),(2775,20),(2796,19),(2799,20),(2803,19),(2814,20),(3159,19),(4225,18),(4351,17),(4352,2),(4354,17),(4357,16),(4360,12),(4363,16),(4366,12),(4372,16),(4468,12),(4469,11),(4543,10),(4786,11),(5176,10),(5179,9),(5184,7),(5202,9),(5221,8),(5464,7),(5619,6),(5620,5),(5641,6),(5959,5),(6026,0),(6697,5),(6698,4),(6762,3),(6824,4),(8289,3),(8992,2)] else
            bif id == 6801 then [(2106,2),(2185,1)] else
            bif id == 6802 then [(2158,1),(2160,0),(2186,1)] else
            bif id == 6803 then [(27,2),(28,1),(29,0),(32,1)] else
            []
        else
          bif Nat.ble 6513 id then
            bif id == 6513 then [(33,1)] else
            bif id == 6514 then [(349,1)] else
            bif id == 6726 then [(490,28)] else
            bif id == 6727 then [(38,28),(331,27)] else
            bif id == 6728 then [(25,25),(46,24),(183,25),(212,24)] else
            []
          else
            bif id == 6507 then [(78,4)] else
            bif id == 6508 then [(161,4)] else
            bif id == 6510 then [(36,4),(394,3)] else
            bif id == 6511 then [(71,3),(321,2),(360,0),(388,2),(391,1),(439,0),(523,1)] else
            bif id == 6512 then [(196,1)] else
            []
      else
        bif Nat.ble 6428 id then
          bif Nat.ble 6501 id then
            bif id == 6501 then [(324,6),(652,5)] else
            bif id == 6502 then [(282,5),(489,4)] else
            bif id == 6503 then [(243,4)] else
            bif id == 6504 then [(236,4)] else
            bif id == 6505 then [(378,4)] else
            bif id == 6506 then [(381,4)] else
            []
          else
            bif id == 6428 then [(160,27),(185,26),(186,25),(213,23),(229,25),(249,23),(521,27),(552,25),(630,27),(688,25),(851,27),(874,25),(1060,27),(1071,25),(1091,27),(1092,25),(1141,27),(1168,25),(1199,27),(1329,25),(1330,27),(1340,25),(1348,27),(1358,25),(1370,24),(1391,23),(1399,24),(1422,23)] else
            bif id == 6429 then [(248,23)] else
            bif id == 6430 then [(542,23),(603,22),(604,23),(692,22),(800,23),(861,22),(862,23),(944,22),(1075,23),(1136,22),(1141,23),(1252,22),(1472,23),(1609,22),(1758,23),(2112,22),(2344,6)] else
            bif id == 6444 then [(1,22),(2,21),(153,22),(183,21)] else
            bif id == 6445 then [(155,22)] else
            []
        else
          bif Nat.ble 6423 id then
            bif id == 6423 then [(149,7),(195,6),(348,5),(417,4),(418,3),(422,0),(435,3),(438,2)] else
            bif id == 6424 then [(21,4),(24,3),(247,1),(248,0),(250,1)] else
            bif id == 6425 then [(426,35),(429,34),(799,33)] else
            bif id == 6426 then [(9,33),(11,22),(211,33),(216,32),(218,22),(445,32),(448,31),(449,30),(453,31),(680,30),(681,29),(682,28),(790,29)] else
            bif id == 6427 then [(50,29),(51,28),(89,27),(249,28),(567,27)] else
            []
          else
            bif id == 6418 then [(62,0),(148,2),(231,1),(256,0),(266,1)] else
            bif id == 6419 then [(48,0),(161,1)] else
            bif id == 6420 then [(15,1)] else
            bif id == 6421 then [(50,1),(180,0),(280,2),(281,1),(379,0),(402,1)] else
            bif id == 6422 then [(46,4),(394,3),(423,2),(446,1),(873,0),(974,3)] else
            []
    else
      bif Nat.ble 4501 id then
        bif Nat.ble 4511 id then
          bif Nat.ble 5425 id then
            bif id == 5425 then [(172,3)] else
            bif id == 5426 then [(374,3)] else
            bif id == 5428 then [(316,3)] else
            bif id == 5430 then [(884,3),(1238,2),(1407,1),(1419,0),(1538,1)] else
            bif id == 6416 then [(608,1)] else
            bif id == 6417 then [(253,1)] else
            []
          else
            bif id == 4511 then [(208,2),(372,1),(373,0),(374,1)] else
            bif id == 5418 then [(141,2),(142,1),(162,0),(194,1),(204,0),(219,1)] else
            bif id == 5422 then [(16,2),(19,1),(68,0),(132,1),(275,0),(277,1)] else
            bif id == 5423 then [(1,1),(17,0),(131,1)] else
            bif id == 5424 then [(52,9),(55,8),(60,3),(100,8),(103,7),(149,3),(171,7),(172,6),(462,3),(465,6),(466,5),(491,3),(493,5),(495,4),(498,3),(499,4),(669,3),(670,4),(971,3)] else
            []
        else
          bif Nat.ble 4506 id then
            bif id == 4506 then [(331,4)] else
            bif id == 4507 then [(278,4)] else
            bif id == 4508 then [(138,4),(1055,3)] else
            bif id == 4509 then [(206,3)] else
            bif id == 4510 then [(114,3),(115,2),(137,0),(144,2)] else
            []
          else
            bif id == 4501 then [(586,9)] else
            bif id == 4502 then [(438,9)] else
            bif id == 4503 then [(110,9),(187,8)] else
            bif id == 4504 then [(8,8),(9,0),(10,8),(11,0),(162,8),(201,7),(202,6),(284,0),(806,6)] else
            bif id == 4505 then [(87,6),(351,5),(352,4),(380,0),(681,4)] else
            []
      else
        bif Nat.ble 4420 id then
          bif Nat.ble 4426 id then
            bif id == 4426 then [(298,11)] else
            bif id == 4427 then [(18,11)] else
            bif id == 4428 then [(440,11)] else
            bif id == 4429 then [(27,11),(137,10)] else
            bif id == 4430 then [(359,10),(502,9)] else
            []
          else
            bif id == 4420 then [(197,2),(198,1),(223,0),(260,1)] else
            bif id == 4421 then [(258,0),(558,1)] else
            bif id == 4423 then [(183,0),(211,1)] else
            bif id == 4424 then [(280,12)] else
            bif id == 4425 then [(388,12),(783,11)] else
            []
        else
          bif Nat.ble 3507 id then
            bif id == 3507 then [(242,1)] else
            bif id == 4415 then [(138,1)] else
            bif id == 4417 then [(31,2),(32,1),(59,0),(153,1)] else
            bif id == 4418 then [(13,6),(183,5),(184,4),(188,0),(227,4),(239,3),(241,2),(244,3),(245,2),(248,3),(249,2),(267,3),(269,2),(274,3),(418,2),(419,1),(443,0),(491,1),(492,0),(494,1)] else
            bif id == 4419 then [(15,2),(16,1),(17,2),(274,1)] else
            []
          else
            bif id == 3502 then [(595,5)] else
            bif id == 3503 then [(439,5),(584,4)] else
            bif id == 3504 then [(65,4),(102,3)] else
            bif id == 3505 then [(266,3),(350,2),(456,1),(459,0),(465,1)] else
            bif id == 3506 then [(533,1)] else
            []
  else
    bif Nat.ble 1511 id then
      bif Nat.ble 2504 id then
        bif Nat.ble 3418 id then
          bif Nat.ble 3425 id then
            bif id == 3425 then [(167,11),(168,10),(256,0),(586,10),(780,9)] else
            bif id == 3426 then [(455,9),(568,8)] else
            bif id == 3428 then [(41,8),(270,7),(381,6)] else
            bif id == 3429 then [(318,6)] else
            bif id == 3430 then [(395,6)] else
            bif id == 3501 then [(194,6),(314,5)] else
            []
          else
            bif id == 3418 then [(110,1),(245,0),(248,1)] else
            bif id == 3421 then [(10,3),(17,2)] else
            bif id == 3422 then [(286,1),(288,0),(289,1)] else
            bif id == 3423 then [(111,1)] else
            bif id == 3424 then [(27,0),(542,1)] else
            []
        else
          bif Nat.ble 2509 id then
            bif id == 2509 then [(227,2)] else
            bif id == 2510 then [(210,2)] else
            bif id == 2511 then [(255,2),(606,1)] else
            bif id == 3415 then [(44,1)] else
            bif id == 3416 then [(26,2),(208,1)] else
            []
          else
            bif id == 2504 then [(39,6),(143,5)] else
            bif id == 2505 then [(20,5),(264,4)] else
            bif id == 2506 then [(160,4),(202,3),(217,2),(484,3),(718,2)] else
            bif id == 2507 then [(88,2)] else
            bif id == 2508 then [(75,2),(175,0),(177,2)] else
            []
      else
        bif Nat.ble 2421 id then
          bif Nat.ble 2426 id then
            bif id == 2426 then [(55,12),(259,11)] else
            bif id == 2428 then [(107,11)] else
            bif id == 2430 then [(146,11)] else
            bif id == 2501 then [(282,11)] else
            bif id == 2502 then [(47,11),(57,10),(303,9)] else
            bif id == 2503 then [(50,9),(53,8),(67,7),(130,8),(264,7),(474,6),(476,5)] else
            []
          else
            bif id == 2421 then [(11,1),(12,0),(13,1),(78,0),(138,2),(141,1),(164,0),(310,1)] else
            bif id == 2422 then [(18,2),(114,1),(308,0),(529,1)] else
            bif id == 2423 then [(385,0),(561,1),(623,0),(626,1)] else
            bif id == 2424 then [(237,1)] else
            bif id == 2425 then [(74,13),(299,12)] else
            []
        else
          bif Nat.ble 1516 id then
            bif id == 1516 then [(348,1),(422,0),(424,1)] else
            bif id == 2415 then [(16,2),(17,1),(27,0),(59,1)] else
            bif id == 2417 then [(24,1)] else
            bif id == 2418 then [(56,2),(59,1),(82,0),(176,1),(234,0),(246,1)] else
            bif id == 2419 then [(42,1)] else
            []
          else
            bif id == 1511 then [(32,2),(779,1)] else
            bif id == 1512 then [(78,1)] else
            bif id == 1513 then [(194,1)] else
            bif id == 1514 then [(297,1)] else
            bif id == 1515 then [(263,1)] else
            []
    else
      bif Nat.ble 1006 id then
        bif Nat.ble 1428 id then
          bif Nat.ble 1503 id then
            bif id == 1503 then [(84,5),(290,2),(344,5),(345,4),(354,2),(362,4),(363,3),(376,2),(377,3),(380,2),(387,3),(390,2),(402,3),(405,2),(406,3),(409,2),(410,3),(415,2),(422,3),(437,2),(449,3),(450,2),(451,3),(452,2),(453,3),(641,2)] else
            bif id == 1504 then [(137,2)] else
            bif id == 1505 then [(124,2)] else
            bif id == 1506 then [(185,2)] else
            bif id == 1507 then [(237,2)] else
            bif id == 1508 then [(37,2)] else
            []
          else
            bif id == 1428 then [(702,15),(1038,14),(1093,13),(1095,12),(1222,11)] else
            bif id == 1429 then [(60,11),(384,10),(386,8)] else
            bif id == 1430 then [(47,8),(511,7),(775,6)] else
            bif id == 1501 then [(409,6)] else
            bif id == 1502 then [(287,6),(343,5)] else
            []
        else
          bif Nat.ble 1421 id then
            bif id == 1421 then [(64,1)] else
            bif id == 1422 then [(28,3),(84,1)] else
            bif id == 1423 then [(88,1)] else
            bif id == 1426 then [(77,21),(442,20),(474,19),(495,0),(496,19),(512,20),(689,19),(917,18)] else
            bif id == 1427 then [(141,18),(191,17),(274,16),(471,15)] else
            []
          else
            bif id == 1006 then [(1,1),(9,0),(17,1),(71,0),(73,1),(100,0),(101,1),(150,0),(151,1),(193,0),(196,1),(197,0),(214,1)] else
            bif id == 1008 then [(8,1),(39,0),(74,1)] else
            bif id == 1009 then [(1,2),(3,1),(5,0),(7,1),(10,0),(18,1),(58,0),(59,1),(119,0),(127,1)] else
            bif id == 1417 then [(32,1)] else
            bif id == 1418 then [(31,1),(123,0),(137,1)] else
            []
      else
        bif Nat.ble 424 id then
          bif Nat.ble 1001 id then
            bif id == 1001 then [(1,1)] else
            bif id == 1002 then [(1,2),(5,1)] else
            bif id == 1003 then [(25,2),(26,0),(27,2),(36,1)] else
            bif id == 1004 then [(108,2),(109,1),(110,0),(118,1),(164,0),(166,1),(181,0),(182,1),(222,0),(223,1),(257,0),(260,1)] else
            bif id == 1005 then [(27,1),(37,0),(46,1),(92,0),(94,1),(109,0),(110,1),(150,0),(151,1),(185,0),(188,1),(189,0),(191,1),(258,0),(259,1),(332,0),(335,1)] else
            []
          else
            bif id == 424 then [(10,39),(12,35),(14,18),(15,17),(47,11),(48,17),(50,13),(60,17),(61,12),(81,17),(312,16),(313,15),(314,11),(340,15),(358,14),(359,2),(377,14),(378,9),(390,14),(393,13),(488,11),(615,10)] else
            bif id == 425 then [(10,10),(81,6),(84,5),(92,4),(118,1),(132,4),(177,10),(178,9),(205,10),(206,9),(266,4),(353,9),(354,8),(411,4),(475,8),(562,7),(563,6),(595,4),(607,6),(608,5),(611,4),(614,5),(615,4),(633,5),(637,4),(639,5),(852,4)] else
            bif id == 426 then [(106,4),(218,3),(225,0),(356,3)] else
            bif id == 428 then [(191,3),(281,2),(417,1)] else
            bif id == 555 then [(125,1),(146,0),(149,1)] else
            []
        else
          bif Nat.ble 419 id then
            bif id == 419 then [(31,83),(106,82),(107,77),(108,76),(113,82),(116,81),(118,78),(124,81),(125,80),(126,78),(127,80),(128,78),(131,80),(135,78),(138,79),(201,78),(375,76)] else
            bif id == 420 then [(9,76),(10,75),(14,74),(25,76),(26,74),(27,69),(28,74),(31,71),(42,74),(44,73),(46,71),(47,69),(52,71),(53,70),(54,69),(120,71),(121,70),(124,69),(127,70),(130,69)] else
            bif id == 421 then [(8,69),(9,66),(12,65),(27,69),(32,68),(33,65),(41,66),(59,65),(61,62),(74,65),(81,64),(97,62),(109,64),(154,62),(155,60),(174,62),(175,60),(177,61),(178,60),(188,61),(190,60),(196,61),(200,60),(202,3),(203,60),(208,61),(212,60),(214,3),(216,60),(218,3),(219,60),(230,61),(268,60),(271,61),(273,60)] else
            bif id == 422 then [(9,60),(10,59),(11,55),(23,60),(34,58),(36,55),(39,58),(40,57),(52,58),(99,57),(101,55),(105,57),(112,55),(116,54),(117,52),(141,51),(142,49),(144,54),(146,51),(179,54),(215,49),(218,54),(253,51),(309,50),(318,49),(319,50),(320,49),(323,50),(578,49)] else
            bif id == 423 then [(11,49),(12,47),(17,40),(38,49),(46,48),(87,47),(89,44),(103,47),(120,46),(135,47),(162,46),(189,47),(215,46),(218,44),(228,46),(229,45),(230,0),(258,45),(271,44),(272,43),(276,40),(289,43),(292,42),(307,40),(308,39),(334,40),(335,39),(483,40),(710,39)] else
            []
          else
            bif id == 414 then [(277,129),(289,128),(345,127)] else
            bif id == 415 then [(70,127),(215,126),(217,125),(339,124),(374,126),(376,125),(510,124),(588,123),(668,122),(697,120),(853,119),(1082,118)] else
            bif id == 416 then [(10,118),(17,116),(136,115),(191,114),(193,113),(238,112),(482,111),(596,110),(723,111),(774,110),(777,109),(819,110),(924,109)] else
            bif id == 417 then [(101,109),(169,108),(346,107),(463,106),(465,105),(491,103),(493,105),(521,103),(525,102),(531,103),(690,102),(705,101),(711,100),(714,99),(733,98),(742,102),(757,101),(762,100),(783,99),(873,98)] else
            bif id == 418 then [(97,98),(104,96),(161,95),(173,94),(175,93),(178,90),(179,94),(180,92),(182,91),(185,90),(187,94),(189,93),(190,87),(192,91),(205,90),(207,89),(237,87),(238,86),(239,84),(240,83),(243,84),(248,85),(263,84),(388,83)] else
            []

private def lookup (i : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | b :: xs => if i < b.1 then b.2 else lookup i xs

private def plateau (lo hi : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | b :: xs => hi < b.1 || (b.1 ≤ lo && plateau lo hi xs)

private theorem flat {lo hi i : Nat} {xs : List (Nat × Nat)}
    (h : plateau lo hi xs = true) (l : lo ≤ i) (u : i < hi) :
    lookup (i+1) xs = lookup i xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp [plateau] at h
    rcases h with h | ⟨h,h'⟩
    · simp [lookup,show i+1 < b.1 by omega,show i < b.1 by omega]
    · simp [lookup,show ¬ i+1 < b.1 by omega,show ¬ i < b.1 by omega,ih h']

private def height (c : Cursor) := lookup c.pc (bands c.scene)

private def mainPort (r : Region) (c : Cursor) : Bool :=
  c.scene == r.site.scene && r.spans.any fun b => b.1 ≤ c.pc && c.pc ≤ b.2

private def gradient (sc pc : Nat) (i : Instr) : Bool :=
  let atPc := fun j => lookup j (bands sc)
  let here := atPc pc
  let next := atPc (pc+1)
  match i.op with
  | .test _ j => max next (atPc j) ≤ here
  | .go j => atPc j ≤ here
  | .jump id j => height ⟨id,j⟩ ≤ here
  | .call id j => height ⟨id,j⟩ + next ≤ here
  | .ret | .returnmenu => true
  | .menu .. => next < here || (next == here && 0 < here &&
      regions.any fun r => mainPort r ⟨sc,pc⟩)
  | .dialog .. => next < here
  | _ => next ≤ here

def globalCheck (prog : Program) :=
  GlobalInvariants.checkProgramAt prog gradient (fun sc b n => plateau b (b+n) (bands sc))

set_option maxHeartbeats 0 in
theorem globalChecked : globalCheck Generated.program = true := by decide +kernel

private theorem main_mem {c : Cursor} (h : mainPort r c = true) : c ∈ ports r := by
  simp only [mainPort,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨eq,b,m,l,u⟩ := h
  have mem : c ∈ r.spans.flatMap (fun b =>
      (List.range' b.1 (b.2+1-b.1)).map (Cursor.mk r.site.scene)) := by
    exact List.mem_flatMap.mpr ⟨b,m,List.mem_map.mpr ⟨c.pc,
      by simp; omega,by simp [← eq]⟩⟩
  unfold ports
  dsimp only
  split
  · exact List.mem_append_left _ mem
  · split
    · exact List.mem_cons_of_mem _ mem
    · exact mem

private def listed (r : Region) (c : Cursor) :=
  if c.scene == r.site.scene then mainPort r c else (ports r).contains c

private theorem listed_mem {c : Cursor} (h : listed r c = true) : c ∈ ports r := by
  unfold listed at h
  split at h
  · exact main_mem h
  · exact List.contains_iff_mem.mp h

/-- Equal-level successors must be owned by this component. A call also
certifies its suspended continuation, including nested helper calls. -/
private def closedAt (r : Region) (c : Cursor) (op : Op) : Bool :=
  let stays := fun d => height d != height c || listed r d
  let next := { c with pc := c.pc+1 }
  match op with
  | .test _ j => stays next && stays ⟨c.scene,j⟩
  | .go j => stays ⟨c.scene,j⟩
  | .jump .. | .returnmenu => false
  | .ret => true
  | .call id j => listed r ⟨id,j⟩ && listed r next && height next == height c
  | _ => stays next

def check (p : Program) (r : Region) : Bool :=
  (ports r).contains r.site && decide (0 < height r.site) && (ports r).all fun c =>
    (p.fetch c).any fun i => drops r c i.op && writes r i.op && closedAt r c i.op

/-- Each title entry starts a separate run. The stack is unbounded. -/
def InRun (prog : Program) (u v : State) :=
  u.cursor.isSome = true ∧ Step prog u v ∧ v.cursor.isSome = true

def level (u : State) :=
  (u.cursor.map height).getD 0 + (u.stack.map height).sum

private def owns (a : Region) : List Cursor → Prop
  | [] => False
  | c :: rest => c ∈ ports a ∧ (height c = 0 → owns a rest)

/-- A zero-level helper belongs to the caller whose continuation is
suspended beneath it. The same helper can serve unrelated components. -/
def Owned (a : Region) (u : State) :=
  ∃ c, u.cursor = some c ∧ owns a (c :: u.stack)

private theorem inside (h : Owned r s) : Inside r s := by
  obtain ⟨c,e,m⟩ := h
  exact ⟨c,((owns.eq_2 ..).mp m).1,e⟩

private theorem fetchRun (e : InRun p s t) :
    ∃ c i a, s.cursor = some c ∧ p.fetch c = some i ∧ execute p s c i.op a = some t := by
  obtain ⟨cur,⟨a,h⟩,_⟩ := e
  cases src : s.cursor with
  | none => simp [src] at cur
  | some c =>
    cases f : p.fetch c with
    | none => simp [transition,src,f] at h
    | some i => exact ⟨c,i,a,rfl,f,by simpa [transition,src,f] using h⟩

private theorem descend (ok : globalCheck p = true) (e : InRun p s t) :
    level t ≤ level s ∧ (level t = level s →
      transition p s .advance = some t ∨ ∃ a ∈ regions, Owned a s) := by
  obtain ⟨c,i,a,src,f,run⟩ := fetchRun e
  have g : gradient c.scene c.pc i = true := GlobalInvariants.checkProgramAt_sound
    (opOk := gradient) (narOk := fun sc b n => plateau b (b+n) (bands sc)) ok
    (fun _ _ _ _ h l u _ _ => decide_eq_true (Nat.le_of_eq (flat h l u))) f
  suffices level t ≤ level s ∧ (level t = level s → a = .advance ∨ ∃ b ∈ regions, Owned b s) by
    refine ⟨this.1,fun eq => (this.2 eq).imp_left ?_⟩
    rintro rfl
    simpa [transition,src,f] using run
  apply execute_cases (motive := fun o b v => gradient c.scene c.pc ⟨i.line,o⟩ = true →
    v.cursor.isSome = true → level v ≤ level s ∧
      (level v = level s → b = .advance ∨ ∃ d ∈ regions, Owned d s))
    run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g e.2.2
  all_goals
    intros
    clear run g
    dsimp only
    intros
    rename_i test live
    simp [gradient,level,src,height,title] at test live ⊢
    try omega
  · split <;> simp [height] <;> omega
  · cases s.stack <;> simp [title,height] <;> omega
  · rcases test with h | ⟨⟨eq,pos⟩,b,m,mem⟩
    · omega
    · exact ⟨Nat.le_of_eq eq,fun _ => ⟨b,m,c,src,by
        rw [owns]
        exact ⟨main_mem mem,fun z => absurd z (Nat.ne_of_gt pos)⟩⟩⟩

private theorem preserve (ok : check p r = true) (e : InRun p s t)
    (eq : level t = level s) (own : Owned r s) : Owned r t := by
  obtain ⟨c,i,a,src,f,run⟩ := fetchRun e
  obtain ⟨d,cur,h⟩ := own
  cases Option.some.inj (cur.symm.trans src)
  rw [owns] at h
  have pass := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 c h.1
  have good : closedAt r c i.op = true := by simp [f] at pass; exact pass.2
  have move (x : Cursor) (m : height x ≠ height c ∨ listed r x = true)
      (same : height x = height c) : owns r (x :: s.stack) := by
    rw [owns]
    exact ⟨listed_mem (m.resolve_left (fun ne => ne same)),fun z => h.2 (same ▸ z)⟩
  apply execute_cases (motive := fun o _ v => closedAt r c o = true →
    v.cursor.isSome = true → level v = level s → Owned r v)
    run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ good e.2.2 eq
  all_goals
    clear e eq run good pass
    intros
    dsimp only
    intros
    simp [closedAt,level,src,Owned,title] at *
    try exact move _ (by assumption) (by assumption)
  · rename_i m same
    split at same <;> simp_all [level] <;> apply move <;> first | exact m.1 | exact m.2 | assumption
  · rename_i m _ _
    rw [owns,owns]
    exact ⟨listed_mem m.1.1,fun _ => ⟨listed_mem m.1.2,fun z => h.2 (m.2 ▸ z)⟩⟩
  · rename_i live same
    cases st : s.stack with
    | nil => simp [st,title] at *
    | cons x xs =>
      simp [st] at same ⊢
      exact st ▸ h.2 (by omega)

private theorem decode (ok : check p r = true) (edge : Edge p r s t) :
    ∃ c op a, s.cursor = some c ∧ execute p s c op a = some t ∧
      drops r c op = true ∧ writes r op = true := by
  obtain ⟨⟨c,m,h⟩,⟨a,run⟩,_⟩ := edge
  have pass := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 c m
  cases f : p.fetch c with
  | none => simp [f] at pass
  | some i =>
    exact ⟨c,i.op,a,h,by simpa [transition,h,f] using run,by simp [f] at pass; exact pass.1⟩

private theorem decrease (ok : check p r = true) (edge : Edge p r s t)
    (away : header r s = false) : rank r t < rank r s := by
  obtain ⟨c,op,a,cur,run,h,_⟩ := decode ok edge
  have ne : c ≠ r.site := by simpa [header,cur] using away
  apply execute_cases (motive := fun o _ u => drops r c o = true → rank r u < rank r s)
    run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  all_goals
    intros
    simp [drops,ne,rank,cur,title] at *
    try omega
  · split <;> simp <;> omega
  · cases s.stack <;> simp [title] <;> omega

/-- The non-header relation is nilpotent from each fixed control stack.
Even intermediate menus consume rank. -/
theorem avoid_bound (ok : check p r = true) {xs : List State}
    (path : Avoid (Edge p r) (header r) s xs t) (away : header r s = false) :
    xs.length + rank r t ≤ rank r s := by
  induction path with
  | nil => simp
  | cons e no _ ih =>
    have := decrease ok e away
    have := ih no
    rw [List.length_cons]
    omega

/-- At a menu boundary we observe the progress cells, not the overwritten
answer register or the animation scratch cells of subroutine 9071. -/
def view (r : Region) (s : State) := r.flags.map fun i => s.regs.read ⟨.f,i⟩

def Projected (p : Program) (r : Region) (x y : List Int) :=
  ∃ s t, Loop (Edge p r) (header r) s t ∧ view r s = x ∧ view r t = y

private def moves (r : Region) (x y : Int) : Prop :=
  y = x ∨ y = 1 ∨ (r.site.scene = 7400 ∧ y = 2)

private theorem transfer (ok : check p r = true) (normal : r.site.scene ≠ 1503)
    (edge : Edge p r s t) (j : Nat) (small : j < 1089) :
    moves r (s.regs.read ⟨.f,j⟩) (t.regs.read ⟨.f,j⟩) := by
  obtain ⟨c,op,a,_,run,_,h⟩ := decode ok edge
  obtain ⟨d,_,dst⟩ := edge.2.2
  apply execute_cases (motive := fun o _ u => writes r o = true → u.cursor = some d →
    moves r (s.regs.read ⟨.f,j⟩) (u.regs.read ⟨.f,j⟩)) run
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h dst
  all_goals intros
  all_goals dsimp only
  all_goals intros
  all_goals try exact .inl rfl
  all_goals try contradiction
  · rename_i k e w _
    simp only [Store.read_write]
    split
    · rename_i eq
      subst k
      simp [writes,normal,show ¬1121 ≤ j by omega] at w
      rcases w.2 with rfl | ⟨eq,rfl⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨eq,rfl⟩)
    · exact .inl rfl
  · split <;> exact .inl rfl
  · cases st : s.stack <;> simp [st,title,moves] at *
  · rename_i k opts i _ w _
    have eq : k = ⟨.f,1089⟩ := eq_of_beq w
    simp [eq,Store.read_write,show j ≠ 1089 by omega,moves]

private inductive Changes (a : Region) : List Int → List Int → Prop where
  | nil : Changes a [] []
  | cons {x y xs ys} : moves a x y → Changes a xs ys → Changes a (x::xs) (y::ys)

private theorem changes (ok : check p r = true) (normal : r.site.scene ≠ 1503)
    (small : ∀ j ∈ r.flags, j < 1089) {x y} (e : Projected p r x y) :
    Changes r x y := by
  obtain ⟨s,t,⟨start,xs,path⟩,rfl,rfl⟩ := e
  clear start
  have point (j : Nat) (lt : j < 1089) :
      moves r (s.regs.read ⟨.f,j⟩) (t.regs.read ⟨.f,j⟩) := by
    induction path with
    | last a _ => exact transfer ok normal a j lt
    | cons a _ _ ih =>
      rcases ih with eq | b
      · rw [eq]; exact transfer ok normal a j lt
      · exact .inr b
  unfold view
  generalize r.flags = l at small ⊢
  induction l with
  | nil => exact .nil
  | cons j js ih =>
    exact .cons (point j (small j (by simp))) (ih fun k h => small k (by simp [h]))

private def remaining : List Int → Nat
  | [] => 0
  | x::xs => (if x = 1 then 0 else 1) + remaining xs

private theorem strict {x y} (h : Changes r x y) (binary : r.site.scene ≠ 7400) :
    x = y ∨ remaining y < remaining x := by
  induction h with
  | nil => exact .inl rfl
  | @cons a b xs ys ab _ ih =>
    simp only [remaining,List.cons.injEq]
    rcases ab with rfl | rfl | ⟨eq,_⟩
    · rcases ih with rfl | lt
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr (by omega)
    · rcases ih with rfl | lt <;> by_cases ha : a = 1 <;> simp [ha] <;> omega
    · contradiction

/-- Powers up to and including the budget, with identity at every budget. -/
inductive Powers {α : Type} (L : α → α → Prop) : Nat → α → α → Prop where
  | refl (n x) : Powers L n x x
  | step {n x y z} : L x y → Powers L n y z → Powers L (n+1) x z

private theorem Powers.star {α : Type} {L : α → α → Prop} {n x y}
    (path : Powers L n x y) : Star L x y := by
  induction path with
  | refl => exact .refl _
  | step e _ ih => exact .step e ih

private theorem bounded {α : Type} {L : α → α → Prop} (μ : α → Nat)
    (lt : ∀ {x y}, L x y → x = y ∨ μ y < μ x) {x y n}
    (path : Star L x y) (le : μ x ≤ n) : Powers L n x y := by
  induction path generalizing n with
  | refl => exact .refl _ _
  | step a _ ih =>
    rcases lt a with rfl | h
    · exact ih le
    · cases n with
      | zero => omega
      | succ => exact .step a (ih (by omega))

private theorem twoTargets {α : Type} {L : α → α → Prop} (a b : α)
    (step : ∀ {x y}, L x y → x = y ∨ y = a ∨ y = b) {x y}
    (path : Star L x y) : Powers L 2 x y := by
  have tail {u v} (p : Star L u v) (start : u = a ∨ u = b) :
      u = v ∨ (L u v ∧ (v = a ∨ v = b)) := by
    induction p with
    | refl => exact .inl rfl
    | @step u w v h _ ih =>
      rcases step h with rfl | mid
      · exact ih start
      rcases ih mid with rfl | ⟨_,last⟩
      · exact .inr ⟨h,mid⟩
      · by_cases eq : u = v
        · exact .inl eq
        by_cases same : u = w
        · subst w; exact ih mid
        have : w = v := by
          rcases start with rfl | rfl <;> rcases mid with rfl | rfl <;>
            rcases last with rfl | rfl <;> first | rfl | contradiction | exact False.elim (same rfl) | exact False.elim (eq rfl)
        subst w
        exact .inr ⟨h,last⟩
  induction path with
  | refl => exact .refl _ _
  | step h p ih =>
    rcases step h with rfl | mid
    · exact ih
    rcases tail p mid with rfl | ⟨e,_⟩
    · exact .step h (.refl _ _)
    · exact .step h (.step e (.refl _ _))

def budget (a : Region) := if a.site.scene == 7400 then 2 else a.flags.length

/-- Exact star identity on the progress projection. This does not identify
full replay histories or discard a concrete continuation obligation. -/
theorem collapse (mem : r ∈ regions) (normal : r.site.scene ≠ 1503)
    (ok : check p r = true) {x y} :
    Star (Projected p r) x y ↔ Powers (Projected p r) (budget r) x y := by
  have valid : regions.all (fun a => a.flags.all (· < 1089) &&
      (a.site.scene != 7400 || a.flags == [621])) = true := by decide
  obtain ⟨sm,shape⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid r mem)
  have move := @changes p r ok normal (fun i m => of_decide_eq_true (List.all_eq_true.mp sm i m))
  constructor
  · intro path
    unfold budget
    split
    · rename_i h
      have one : r.flags = [621] := by simpa [eq_of_beq h] using shape
      apply twoTargets [1] [2] _ path
      intro u v e
      have a := move e
      have len : u.length = 1 := by
        obtain ⟨_,_,_,rfl,_⟩ := e
        simp [view,one]
      cases a with
      | nil => contradiction
      | cons ab rest =>
        cases rest with
        | nil => simp [moves] at ab; simp; rcases ab with rfl | rfl | ⟨_,rfl⟩ <;> simp
        | cons => simp at len
    · rename_i ne
      have bin : r.site.scene ≠ 7400 := by simpa using ne
      cases path with
      | refl => exact .refl _ _
      | step e rest =>
        apply bounded remaining (fun a => strict (move a) bin) (.step e rest)
        obtain ⟨_,_,_,rfl,_⟩ := e
        unfold view
        induction r.flags with
        | nil => exact Nat.le_refl _
        | cons _ _ ih => simp only [List.map_cons,remaining,List.length_cons]; split <;> omega
  · exact Powers.star

/-! Both retry components in 1503 implement the same protocol. Prepay one
increment at the header. After the third increment the secondary menu has
only two answers, so its apparent CFG edge back to the header is infeasible. -/
private inductive Phase where
  | out | base | pick | paid | test | third | either | one
  deriving DecidableEq

private def phase (c : Cursor) : Phase :=
  match c.pc with
  | 384 | 409 | 419 | 452 => .base
  | 385 | 420 => .pick
  | 386 | 390 | 391 | 392 | 393 | 421 | 437 | 438 | 439 | 440 => .paid
  | 394 | 441 => .test
  | 395 | 396 | 397 | 398 | 399 | 400 | 442 | 443 | 444 | 445 | 446 | 447 => .third
  | 401 | 448 => .either
  | 405 | 450 => .one
  | _ => .out

private def answer : Slot := ⟨.f,1089⟩
private def counter : Slot := ⟨.f,800⟩

private def protocol (c : Cursor) (op : Op) : Bool :=
  let dest := fun i => phase ⟨c.scene,i⟩
  let next := dest (c.pc+1)
  match op with
  | .nar _ => (phase c == .base && next == .pick) ||
      (phase c == .paid && next == .paid) || (phase c == .third && next == .third)
  | .go i => phase c == .base && dest i == .base
  | .menu k os => k == answer && ((phase c == .pick && next == .paid) ||
      (phase c == .third && next == .either && os.size == 2))
  | .set k e => phase c == .paid && next == .test && k == counter &&
      e == .bin .add (.read counter) (.lit 1)
  | .test e i =>
    (phase c == .paid && (next == .paid || next == .out) &&
      (dest i == .paid || dest i == .out)) ||
    (phase c == .test && next == .third && dest i == .base &&
      e == .bin .eq (.read counter) (.lit 3)) ||
    (phase c == .either && next == .out && dest i == .one &&
      e == .bin .eq (.read answer) (.lit 0)) ||
    (phase c == .one && next == .out && e == .bin .eq (.read answer) (.lit 1))
  | _ => false

private def valid (q : Phase) (s : Store) : Prop :=
  match q with
  | .out => False
  | .base | .pick => s.read counter ≠ 3
  | .either => s.read answer = 0 ∨ s.read answer = 1
  | .one => s.read answer = 1
  | _ => True

private def credit (q : Phase) (s : Store) : Int :=
  s.read counter + if q = .paid then 1 else 0

private theorem protocol_step {c d : Cursor} {a : Action} {o : Op}
    (ok : protocol c o = true) (run : execute p s c o a = some t)
    (dst : t.cursor = some d) (inside : phase d ≠ .out)
    (pre : valid (phase c) s.regs) :
    valid (phase d) t.regs ∧ credit (phase d) t.regs =
      credit (phase c) s.regs + if phase c = .pick then 1 else 0 := by
  cases o <;> simp [protocol] at ok
  all_goals cases a <;> simp [execute,guard,failure] at run
  all_goals try split at run
  all_goals cases run
  all_goals simp [title] at dst
  all_goals subst d
  case' test.advance.isTrue =>
    all_goals rcases ok with (((⟨⟨_,_ | _⟩,_ | _⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩)
  case' test.advance.isFalse =>
    rcases ok with (((⟨⟨_,_ | _⟩,_ | _⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩)
  case' menu => rcases ok with ⟨rfl, _ | _⟩
  case' nar => rcases ok with (_ | _) | _
  all_goals simp_all [valid,credit,Expr.eval,truth,Store.read_write,show counter ≠ answer by decide]
  all_goals omega

/-! In 4418 the structural back edge sets F406. On the next pass the
guard at 238 must fall through, so even a single return is impossible. -/
private def flag : Slot := ⟨.f,406⟩

private def openPc (i : Nat) := 238 < i && i != 241 && i != 242 && i != 273
private def marked (i : Nat) := i ≤ 238 || i == 273

private def barrier (c : Cursor) (op : Op) : Bool :=
  let n := c.pc+1
  match op with
  | .nar _ => openPc n || (marked n && marked c.pc) || c.pc == 241
  | .go i => openPc i || (marked i && marked c.pc)
  | .set k e => openPc n || (marked n && k == flag && e == .lit 1)
  | .test e i => openPc n && (openPc i ||
      (marked c.pc && e == .bin .eq (.read flag) (.lit 1)))
  | .menu .. => openPc n
  | _ => false

private def safe (i : Nat) (regs : Store) :=
  openPc i = true ∨ (marked i = true ∧ regs.read flag = 1)

private theorem barrier_step {c d : Cursor} {a : Action} {o : Op}
    (ok : barrier c o = true) (run : execute p s c o a = some t)
    (dst : t.cursor = some d) (pre : c.pc = 242 ∨ safe c.pc s.regs) :
    safe d.pc t.regs := by
  have forced (h : marked c.pc = true) : s.regs.read flag = 1 := by
    simp [safe,openPc,marked] at pre h
    omega
  have ne : c.pc ≠ 241 := by intro eq; simp [safe,eq,openPc,marked] at pre
  cases o <;> simp only [barrier,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  all_goals try contradiction
  all_goals cases a <;> simp [execute,guard,failure] at run
  all_goals try split at run
  all_goals cases run
  all_goals simp [title] at dst
  all_goals subst d
  case set =>
    rcases ok with h | ⟨⟨h,rfl⟩,rfl⟩
    · exact .inl h
    · exact .inr ⟨h,by simp [Store.read_write,Expr.eval]⟩
  case test.advance.isTrue =>
    rcases ok.2 with h | ⟨m,rfl⟩
    · exact .inl h
    · simp [Expr.eval,forced m,truth] at *
  case test.advance.isFalse => exact .inl ok.1
  case go =>
    rcases ok with h | ⟨h,m⟩
    · exact .inl h
    · exact .inr ⟨h,forced m⟩
  case nar =>
    rcases ok with (h | ⟨h,m⟩) | h
    · exact .inl h
    · exact .inr ⟨h,forced m⟩
    · contradiction
  case menu => exact .inl ok

private def reset (p : Program) (a : Region) :=
  2 ≤ a.site.pc &&
  (p.fetch ⟨1503,a.site.pc-2⟩).map Instr.op == some (.set counter (.lit 0)) &&
  ((p.fetch ⟨1503,a.site.pc-1⟩).any fun i => i.op matches .nar _)

/-- Phase labels are shared between retry sites. Only genuine exits may
leave the region, never an edge into another copy of the protocol. -/
private def retryTarget (a : Region) (op : Op) : Bool :=
  match op with
  | .go j => j + 1 == a.site.pc && mainPort a ⟨1503,j⟩
  | .test _ j => phase ⟨1503,j⟩ == .out || mainPort a ⟨1503,j⟩
  | _ => true

def certify (prog : Program) (a : Region) :=
  check prog a && ((a.site.scene != 1503 || reset prog a && (ports a).all fun c =>
    phase c != .out && (phase c == .pick) == (c == a.site) &&
    (prog.fetch c).any fun i => protocol c i.op && retryTarget a i.op) &&
    (a.site.scene != 4418 || (ports a).all fun c =>
      (prog.fetch c).any fun i => barrier c i.op))

private theorem info (ok : certify p r = true) (retry : r.site.scene = 1503)
    {c : Cursor} (m : c ∈ ports r) :
    phase c ≠ .out ∧ (phase c = .pick ↔ c = r.site) ∧
      ((p.fetch c).any fun i => protocol c i.op) = true := by
  simp [certify,retry] at ok
  obtain ⟨⟨out,eq⟩,pass⟩ := ok.2.2 c m
  have iff : (phase c == .pick) = true ↔ (c == r.site) = true := by rw [eq]
  refine ⟨out,by simpa using iff,?_⟩
  cases f : p.fetch c <;> simp [f] at pass ⊢
  exact pass.1

private def phaseAt (s : State) := (s.cursor.map phase).getD .out

private theorem charge (ok : certify p r = true) (retry : r.site.scene = 1503)
    (edge : Edge p r s t) (pre : valid (phaseAt s) s.regs) :
    valid (phaseAt t) t.regs ∧ credit (phaseAt t) t.regs =
      credit (phaseAt s) s.regs + if header r s then 1 else 0 := by
  obtain ⟨⟨c,m,src⟩,⟨a,run⟩,⟨d,n,dst⟩⟩ := edge
  obtain ⟨_,pick,pass⟩ := info ok retry m
  cases f : p.fetch c with
  | none => simp [f] at pass
  | some i =>
    have ex : execute p s c i.op a = some t := by simpa [transition,src,f] using run
    simp [phaseAt,src] at pre
    simpa [phaseAt,dst,src,pick,header] using
      protocol_step (by simpa [f] using pass) ex dst (info ok retry n).1 pre

private theorem increment (ok : certify p r = true) (retry : r.site.scene = 1503)
    (h : Loop (Edge p r) (header r) s t) (lt : s.regs.read counter < 3) :
    t.regs.read counter = s.regs.read counter + 1 ∧ t.regs.read counter ≠ 3 := by
  have hit {u v xs} (path : Hit (Edge p r) (header r) u xs v)
      (pre : valid (phaseAt u) u.regs) :
      valid (phaseAt v) v.regs ∧ credit (phaseAt v) v.regs =
        credit (phaseAt u) u.regs + if header r u then 1 else 0 := by
    induction path with
    | last e _ => exact charge ok retry e pre
    | cons e no _ ih =>
      obtain ⟨post,eq⟩ := charge ok retry e pre
      simpa [no,eq] using ih post
  obtain ⟨start,_,path⟩ := h
  have pick : phase r.site = .pick := (info ok retry
    (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1)).2.1.mpr rfl
  have hs : phaseAt s = .pick := by simp [phaseAt,eq_of_beq start,pick]
  have ht : phaseAt t = .pick := by simp [phaseAt,eq_of_beq path.ends,pick]
  have effect := hit path (by simp [hs,valid]; omega)
  simpa [hs,ht,credit,valid,start,and_comm] using effect

/-- From the initialized counter, at most two full-state first returns,
including paths through any in-component secondary menu. -/
theorem retry_collapse (ok : certify p r = true) (retry : r.site.scene = 1503)
    (zero : s.regs.read ⟨.f,800⟩ = 0) :
    Star (Loop (Edge p r) (header r)) s t ↔ Powers (Loop (Edge p r) (header r)) 2 s t := by
  constructor
  · intro path
    change s.regs.read counter = 0 at zero
    suffices ∀ {n : Nat}, s.regs.read counter + n = (2 : Int) → s.regs.read counter < 3 →
        Powers (Loop (Edge p r) (header r)) n s t from this (by omega) (by omega)
    clear zero
    intro n eq lt
    induction path generalizing n with
    | refl => exact .refl _ _
    | step e _ ih =>
      have := increment ok retry e lt
      cases n with
      | zero => omega
      | succ => exact .step e (ih (by omega) (by omega))
  · exact Powers.star

theorem initialized (ok : certify p r = true) (retry : r.site.scene = 1503)
    (src : s.cursor = some ⟨1503,r.site.pc-2⟩) :
    ∃ u, AutoDag.Segment p s 2 u ∧ header r u = true ∧ u.regs.read ⟨.f,800⟩ = 0 := by
  simp [certify,retry,reset] at ok
  obtain ⟨⟨le,init⟩,line⟩ := ok.2.1
  cases f : p.fetch ⟨1503,r.site.pc-2⟩ with
  | none => simp [f] at init
  | some i =>
    simp [f] at init
    cases g : p.fetch ⟨1503,r.site.pc-1⟩ with
    | none => simp [g] at line
    | some j =>
      let v := { s with cursor := some ⟨1503,r.site.pc-1⟩, regs := s.regs.write counter 0 }
      refine ⟨{ v with cursor := some r.site },.cons (u := v) ?_ (.cons ?_ (.nil _)),
        by simp [header],by simp [v,counter,Store.read_write]⟩
      · simp [transition,src,f,init,execute,Expr.eval,v,show r.site.pc-2+1 = r.site.pc-1 by omega]
      · cases h : j.op <;> simp [g,h] at line
        simp [transition,v,g,h,execute,show r.site.pc-1+1 = r.site.pc by omega]
        rw [← retry]

theorem no_return (ok : certify p r = true) (site : r.site = ⟨4418,242⟩) :
    ¬ Loop (Edge p r) (header r) s t := by
  let P := fun u : State => ∃ d : Cursor, u.cursor = some d ∧ safe d.pc u.regs
  have step {u v} (e : Edge p r u v) (pre : header r u = true ∨ P u) : P v := by
    obtain ⟨⟨c,m,src⟩,⟨a,run⟩,⟨d,_,dst⟩⟩ := e
    have passed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
    simp [site] at passed
    have h := passed c m
    cases f : p.fetch c with
    | none => simp [f] at h
    | some i =>
      have ex : execute p u c i.op a = some v := by simpa [transition,src,f] using run
      refine ⟨d,dst,barrier_step (by simpa [f] using h) ex dst ?_⟩
      simp [P,header,src,site] at pre
      rcases pre with rfl | h
      · exact .inl rfl
      · exact .inr h
  have finish {u v xs} (path : Hit (Edge p r) (header r) u xs v)
      (pre : header r u = true ∨ P u) : P v := by
    induction path with
    | last e _ => exact step e pre
    | cons e _ _ ih => exact ih (.inr (step e pre))
  rintro ⟨start,_,path⟩
  have := finish path (.inl start)
  simp [P,eq_of_beq path.ends,site,safe,openPc,marked] at this

set_option maxHeartbeats 0 in
theorem checked : regions.all (certify Generated.program) = true := by decide +kernel

/-- Every listed region has a finite non-header part and a bounded
first-return star, on full states for retries and on progress otherwise. -/
theorem classified (mem : r ∈ regions) :
    (∀ {u v xs}, Avoid (Edge Generated.program r) (header r) u xs v →
      header r u = false → xs.length + rank r v ≤ rank r u) ∧
    (if r.site.scene = 1503 then
      ∀ {u v : State}, u.regs.read ⟨.f,800⟩ = 0 →
        (Star (Loop (Edge Generated.program r) (header r)) u v ↔
          Powers (Loop (Edge Generated.program r) (header r)) 2 u v)
    else ∀ {x y}, Star (Projected Generated.program r) x y ↔
        Powers (Projected Generated.program r) (budget r) x y) := by
  have ok := List.all_eq_true.mp checked r mem
  have h := (Bool.and_eq_true_iff.mp ok).1
  refine ⟨fun path away => avoid_bound h path away,?_⟩
  split
  · exact fun z => retry_collapse ok (by assumption) z
  · exact collapse mem (by assumption) h

variable {xs : List State}

private theorem monotoneRun (ok : globalCheck p = true) (w : Walk (InRun p) s xs t) :
    level t ≤ level s := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons e _ ih => exact Nat.le_trans ih (descend ok e).1

private theorem confined (ok : globalCheck p = true) (localOk : check p r = true)
    (w : Walk (InRun p) s xs t) (eq : level t = level s) (start : Owned r s) :
    Walk (Edge p r) s xs t ∧ Owned r t := by
  induction w with
  | nil => exact ⟨.nil _,start⟩
  | cons e tail ih =>
    have := monotoneRun ok tail
    have := (descend ok e).1
    have next := preserve localOk e (by omega) start
    obtain ⟨path,finish⟩ := ih (by omega) next
    exact ⟨.cons ⟨inside start,e.2.1,inside next⟩ path,finish⟩

private theorem localCheck (mem : r ∈ regions) : check Generated.program r = true :=
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked r mem)).1

/-- A genuine exit strictly lowers the stack-sensitive component level.
Every subsequent step in this run is nonincreasing. -/
theorem exit_lower {u : State} (mem : r ∈ regions) (start : Owned r s)
    (e : InRun Generated.program s u) (exit : ¬ Inside r u)
    (tail : Walk (InRun Generated.program) u xs t) : level t < level s := by
  apply Nat.lt_of_le_of_lt (monotoneRun globalChecked tail)
  exact Nat.lt_of_le_of_ne (descend globalChecked e).1 fun eq =>
    exit (inside (preserve (localCheck mem) e eq start))

/-- Once a run leaves a component, even through an unlisted helper, it
cannot return to its original control configuration. -/
theorem no_excursion (mem : r ∈ regions) (start : Owned r s)
    (w : Walk (InRun Generated.program) s xs t) (eq : level t = level s) :
    Walk (Edge Generated.program r) s xs t :=
  (confined globalChecked (localCheck mem) w eq start).1

private theorem hitWalk {R : State → State → Prop} {H : State → Bool}
    (h : Hit R H s xs t) : Walk R s xs t := by
  induction h with
  | last e _ => exact .cons e (.nil _)
  | cons e _ _ ih => exact .cons e ih

/-- First returns to the same activation are covered by the local Kleene
proofs. Neither the input trace nor any register value is restricted. -/
theorem return_complete (mem : r ∈ regions) (same : s.stack = t.stack)
    (path : Loop (InRun Generated.program) (header r) s t) :
    Loop (Edge Generated.program r) (header r) s t := by
  obtain ⟨start,ys,h⟩ := path
  have src := eq_of_beq start
  have dst := eq_of_beq h.ends
  have b := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (localCheck mem)).1
  have own : Owned r s := ⟨r.site,src,by
    rw [owns]
    exact ⟨List.contains_iff_mem.mp b.1,fun z => absurd z (Nat.ne_of_gt (of_decide_eq_true b.2))⟩⟩
  have w := no_excursion mem own (hitWalk h) (by simp [level,src,dst,same])
  refine ⟨start,ys,?_⟩
  clear start own src dst same
  induction h with
  | last _ yes => cases w with | cons e _ => exact .last e yes
  | cons _ no _ ih => cases w with | cons e tail => exact .cons e no (ih tail)

/-- On a plateau, either every step consumes automatic rank or some input
has established component ownership all the way to the end of the walk. -/
private theorem plateauWalk (w : Walk (InRun Generated.program) s xs t)
    (eq : level t = level s) :
    xs.length + AutoDag.rank AutoDag.certificate t ≤ AutoDag.rank AutoDag.certificate s ∨
      ∃ a ∈ regions, Owned a t := by
  induction w with
  | nil => simp
  | cons e tail ih =>
    have d := descend globalChecked e
    have := monotoneRun globalChecked tail
    have le := d.1
    rcases d.2 (by omega) with adv | ⟨a,m,own⟩
    · rcases ih (by omega) with bound | last
      · have := AutoDag.decreases AutoDag.certified adv
        left
        rw [List.length_cons]
        omega
      · exact .inr last
    · exact .inr ⟨a,m,(confined globalChecked (localCheck m) (.cons e tail) eq own).2⟩

/-- Global feedback completeness for a single run, at arbitrary call
depth. Title re-entry starts a new run and can of course revisit a menu. -/
theorem cycle_header (w : Walk (InRun Generated.program) s xs t)
    (nonempty : xs ≠ []) (cur : s.cursor = t.cursor) (stk : s.stack = t.stack) :
    ∃ a ∈ regions, ∃ u ∈ s :: xs, header a u = true := by
  have eq : level t = level s := by simp [level,cur,stk]
  have pos : 0 < xs.length := by cases xs <;> simp_all
  rcases plateauWalk w eq with bound | ⟨a,m,h⟩
  · simp [AutoDag.rank,cur,stk] at bound
    omega
  have own : Owned a s := by simpa only [Owned,cur,stk] using h
  have path := no_excursion m own w eq
  refine ⟨a,m,?_⟩
  by_cases yes : ∃ u ∈ s :: xs, header a u = true
  · exact yes
  have away (u) (mem : u ∈ s :: xs) : header a u = false :=
    Bool.eq_false_iff.mpr fun hit => yes ⟨u,mem,hit⟩
  have avoid {u v ys} (walk : Walk (Edge Generated.program a) u ys v)
      (no : ∀ z ∈ ys, header a z = false) : Avoid (Edge Generated.program a) (header a) u ys v := by
    induction walk with
    | nil => exact .nil _
    | cons e _ ih => exact .cons e (no _ (.head _)) (ih fun _ b => no _ (.tail _ b))
  have bound := avoid_bound (localCheck m) (avoid path fun _ b => away _ (.tail _ b))
    (away _ (.head _))
  simp [rank,cur,stk] at bound
  omega

end Clannad.KleeneLoop.MenuCycles
