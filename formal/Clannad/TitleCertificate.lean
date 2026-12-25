import Clannad.Generated.TitleProduct

namespace Clannad.TitleGuards.Steam

-- Limit each independent kernel reduction to one slice of the certificate.
set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem node0 : checkRange diagram.nodeOk 0 2048 = true := by decide +kernel
private theorem node1 : checkRange diagram.nodeOk 2048 4096 = true := by decide +kernel
private theorem node2 : checkRange diagram.nodeOk 4096 6144 = true := by decide +kernel
private theorem node3 : checkRange diagram.nodeOk 6144 8192 = true := by decide +kernel
private theorem node4 : checkRange diagram.nodeOk 8192 10240 = true := by decide +kernel
private theorem node5 : checkRange diagram.nodeOk 10240 12288 = true := by decide +kernel
private theorem node6 : checkRange diagram.nodeOk 12288 14336 = true := by decide +kernel
private theorem node7 : checkRange diagram.nodeOk 14336 16384 = true := by decide +kernel
private theorem node8 : checkRange diagram.nodeOk 16384 18432 = true := by decide +kernel
private theorem node9 : checkRange diagram.nodeOk 18432 20480 = true := by decide +kernel
private theorem node10 : checkRange diagram.nodeOk 20480 22528 = true := by decide +kernel
private theorem node11 : checkRange diagram.nodeOk 22528 24576 = true := by decide +kernel
private theorem node12 : checkRange diagram.nodeOk 24576 26624 = true := by decide +kernel
private theorem node13 : checkRange diagram.nodeOk 26624 28672 = true := by decide +kernel
private theorem node14 : checkRange diagram.nodeOk 28672 30720 = true := by decide +kernel
private theorem node15 : checkRange diagram.nodeOk 30720 31500 = true := by decide +kernel

private theorem nodeChecks : ∀ i, i < 31500 → diagram.nodeOk i = true :=
  fun i => (splitSection (splitSection (splitSection (splitSection (checkedSection node0)
    (checkedSection node1))
    (splitSection (checkedSection node2)
    (checkedSection node3)))
    (splitSection (splitSection (checkedSection node4)
    (checkedSection node5))
    (splitSection (checkedSection node6)
    (checkedSection node7))))
    (splitSection (splitSection (splitSection (checkedSection node8)
    (checkedSection node9))
    (splitSection (checkedSection node10)
    (checkedSection node11)))
    (splitSection (splitSection (checkedSection node12)
    (checkedSection node13))
    (splitSection (checkedSection node14)
    (checkedSection node15))))) i (Nat.zero_le i)

private theorem group0 : checkRange diagram.groupOk 0 256 = true := by decide +kernel
private theorem group1 : checkRange diagram.groupOk 256 512 = true := by decide +kernel
private theorem group2 : checkRange diagram.groupOk 512 768 = true := by decide +kernel
private theorem group3 : checkRange diagram.groupOk 768 1024 = true := by decide +kernel
private theorem group4 : checkRange diagram.groupOk 1024 1280 = true := by decide +kernel
private theorem group5 : checkRange diagram.groupOk 1280 1536 = true := by decide +kernel
private theorem group6 : checkRange diagram.groupOk 1536 1792 = true := by decide +kernel
private theorem group7 : checkRange diagram.groupOk 1792 2048 = true := by decide +kernel
private theorem group8 : checkRange diagram.groupOk 2048 2224 = true := by decide +kernel

private theorem groupChecks : ∀ i, i < 2224 → diagram.groupOk i = true :=
  fun i => (splitSection (splitSection (splitSection (checkedSection group0)
    (checkedSection group1))
    (splitSection (checkedSection group2)
    (checkedSection group3)))
    (splitSection (splitSection (checkedSection group4)
    (checkedSection group5))
    (splitSection (checkedSection group6)
    (splitSection (checkedSection group7)
    (checkedSection group8))))) i (Nat.zero_le i)

private theorem row0 : checkRange diagram.rowOk 0 1024 = true := by decide +kernel
private theorem row1 : checkRange diagram.rowOk 1024 2048 = true := by decide +kernel
private theorem row2 : checkRange diagram.rowOk 2048 3072 = true := by decide +kernel
private theorem row3 : checkRange diagram.rowOk 3072 4096 = true := by decide +kernel
private theorem row4 : checkRange diagram.rowOk 4096 5120 = true := by decide +kernel
private theorem row5 : checkRange diagram.rowOk 5120 6144 = true := by decide +kernel
private theorem row6 : checkRange diagram.rowOk 6144 7168 = true := by decide +kernel
private theorem row7 : checkRange diagram.rowOk 7168 8192 = true := by decide +kernel
private theorem row8 : checkRange diagram.rowOk 8192 9216 = true := by decide +kernel
private theorem row9 : checkRange diagram.rowOk 9216 10240 = true := by decide +kernel
private theorem row10 : checkRange diagram.rowOk 10240 11264 = true := by decide +kernel
private theorem row11 : checkRange diagram.rowOk 11264 12288 = true := by decide +kernel
private theorem row12 : checkRange diagram.rowOk 12288 13312 = true := by decide +kernel
private theorem row13 : checkRange diagram.rowOk 13312 14336 = true := by decide +kernel
private theorem row14 : checkRange diagram.rowOk 14336 15360 = true := by decide +kernel
private theorem row15 : checkRange diagram.rowOk 15360 16384 = true := by decide +kernel
private theorem row16 : checkRange diagram.rowOk 16384 17408 = true := by decide +kernel
private theorem row17 : checkRange diagram.rowOk 17408 18432 = true := by decide +kernel
private theorem row18 : checkRange diagram.rowOk 18432 19456 = true := by decide +kernel
private theorem row19 : checkRange diagram.rowOk 19456 20480 = true := by decide +kernel
private theorem row20 : checkRange diagram.rowOk 20480 21504 = true := by decide +kernel
private theorem row21 : checkRange diagram.rowOk 21504 22528 = true := by decide +kernel
private theorem row22 : checkRange diagram.rowOk 22528 23552 = true := by decide +kernel
private theorem row23 : checkRange diagram.rowOk 23552 24576 = true := by decide +kernel
private theorem row24 : checkRange diagram.rowOk 24576 25600 = true := by decide +kernel
private theorem row25 : checkRange diagram.rowOk 25600 26624 = true := by decide +kernel
private theorem row26 : checkRange diagram.rowOk 26624 27648 = true := by decide +kernel
private theorem row27 : checkRange diagram.rowOk 27648 28672 = true := by decide +kernel
private theorem row28 : checkRange diagram.rowOk 28672 29696 = true := by decide +kernel
private theorem row29 : checkRange diagram.rowOk 29696 30720 = true := by decide +kernel
private theorem row30 : checkRange diagram.rowOk 30720 31744 = true := by decide +kernel
private theorem row31 : checkRange diagram.rowOk 31744 32768 = true := by decide +kernel
private theorem row32 : checkRange diagram.rowOk 32768 33792 = true := by decide +kernel
private theorem row33 : checkRange diagram.rowOk 33792 34816 = true := by decide +kernel
private theorem row34 : checkRange diagram.rowOk 34816 35840 = true := by decide +kernel
private theorem row35 : checkRange diagram.rowOk 35840 36864 = true := by decide +kernel
private theorem row36 : checkRange diagram.rowOk 36864 37888 = true := by decide +kernel
private theorem row37 : checkRange diagram.rowOk 37888 38912 = true := by decide +kernel
private theorem row38 : checkRange diagram.rowOk 38912 39936 = true := by decide +kernel
private theorem row39 : checkRange diagram.rowOk 39936 40960 = true := by decide +kernel
private theorem row40 : checkRange diagram.rowOk 40960 41984 = true := by decide +kernel
private theorem row41 : checkRange diagram.rowOk 41984 43008 = true := by decide +kernel
private theorem row42 : checkRange diagram.rowOk 43008 43465 = true := by decide +kernel

private theorem rowChecks : ∀ i, i < 43465 → diagram.rowOk i = true :=
  fun i => (splitSection (splitSection (splitSection (splitSection (splitSection (checkedSection row0)
    (checkedSection row1))
    (splitSection (checkedSection row2)
    (splitSection (checkedSection row3)
    (checkedSection row4))))
    (splitSection (splitSection (checkedSection row5)
    (checkedSection row6))
    (splitSection (checkedSection row7)
    (splitSection (checkedSection row8)
    (checkedSection row9)))))
    (splitSection (splitSection (splitSection (checkedSection row10)
    (checkedSection row11))
    (splitSection (checkedSection row12)
    (splitSection (checkedSection row13)
    (checkedSection row14))))
    (splitSection (splitSection (checkedSection row15)
    (splitSection (checkedSection row16)
    (checkedSection row17)))
    (splitSection (checkedSection row18)
    (splitSection (checkedSection row19)
    (checkedSection row20))))))
    (splitSection (splitSection (splitSection (splitSection (checkedSection row21)
    (checkedSection row22))
    (splitSection (checkedSection row23)
    (splitSection (checkedSection row24)
    (checkedSection row25))))
    (splitSection (splitSection (checkedSection row26)
    (splitSection (checkedSection row27)
    (checkedSection row28)))
    (splitSection (checkedSection row29)
    (splitSection (checkedSection row30)
    (checkedSection row31)))))
    (splitSection (splitSection (splitSection (checkedSection row32)
    (checkedSection row33))
    (splitSection (checkedSection row34)
    (splitSection (checkedSection row35)
    (checkedSection row36))))
    (splitSection (splitSection (checkedSection row37)
    (splitSection (checkedSection row38)
    (checkedSection row39)))
    (splitSection (checkedSection row40)
    (splitSection (checkedSection row41)
    (checkedSection row42))))))) i (Nat.zero_le i)

theorem valid : diagram.Valid := ⟨by decide, nodeChecks, groupChecks, rowChecks⟩

end Clannad.TitleGuards.Steam
