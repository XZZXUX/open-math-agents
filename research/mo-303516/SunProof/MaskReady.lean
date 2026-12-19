import SunProof.MaskPart0
import SunProof.MaskPart1
import SunProof.MaskPart2
import SunProof.MaskPart3
import SunProof.MaskTest
import SunProof.MaskBound

/-! Reassemble all independently checked 2^14-element blocks. -/
namespace Sun303516.Mask

theorem glue {i j a b : ℕ} (h : block i j = a) (h' : block i (j+2^i) = b) :
    block (i+1) j = a+b := by rw [block,h,h']

theorem table_checked : Valid (block 18 0) := by
  have he := (glue (glue (glue (glue block0 block1) (glue block2 block3)) (glue (glue block4 block5) (glue block6 block7))) (glue (glue (glue block8 block9) (glue block10 block11)) (glue (glue block12 block13) (glue block14 block15))))
  have hh : block 18 0 = total := he.trans (by decide +kernel)
  rw [hh]
  exact checked

theorem finite_product {S : Finset ℕ} (h : Analytic.CyclicSet S) (hk : S.card < 36864+4) :
    Analytic.D S < 4 := small_product table_checked h hk

end Sun303516.Mask
#print axioms Sun303516.Mask.finite_product
