import SunProof.Eval

/-! Checked representatives at a fixed precision. -/
namespace Sun303516.Dyadic

structure Entry (P : Param) where
  prime : ℕ
  value : ℕ
  ok : check P prime value = true

theorem Entry.spec {P : Param} (e : Entry P) (h : Valid P) (hp : Odd e.prime) :
    (Q (P.k+P.n) e.prime : ℤ) ≡ (e.value:ℤ) [ZMOD ((2^P.b:ℕ):ℤ)] :=
  cast_eq (h.sound hp e.ok)

end Sun303516.Dyadic
