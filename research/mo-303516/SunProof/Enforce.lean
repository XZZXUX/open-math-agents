import SunProof.Rows
import SunProof.Box

/-! The exact checker implies separation for *all* odd integers within
the specified prime and exponent bounds. -/
namespace Sun303516.Checker
open Sun303516.Dyadic Finset Height

variable {P : Param} {vec : ℕ → Entry P} {n K X E : ℕ}
variable {I : ℕ → ℕ} {A : ℕ → ℕ → ℕ}

structure Listed (vec : ℕ → Entry P) (n X : ℕ) : Prop where
  pos : 0 < n
  first : (vec 0).prime = 3
  odd : ∀ i : Fin n, (vec i).prime % 2 = 1
  distinct : ∀ i j : Fin n, (vec i).prime = (vec j).prime → i = j
  covers : ∀ p : Fin (X+1), p.val.Prime → p.val ≠ 2 →
    ∃ i : Fin n, (vec i).prime = p.val

theorem Listed.prod (h : Listed vec n X) {x : ℕ} (hx : Boxed X E x) :
    ∃ a : Fin n → ℕ, (∀ i, a i ≤ 2^E) ∧
      (∏ i : Fin n, (vec i).prime ^ a i) = x := by
  let q := fun i : Fin n => (vec i).prime
  let U := (univ : Finset (Fin n)).image q
  have sub : x.primeFactors ⊆ U := by
    intro p hp
    have hne : p ≠ 2 := fun he => hx.1.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨i,hi⟩ := h.covers ⟨p,by have := (hx.2 p hp).1; omega⟩
      (Nat.prime_of_mem_primeFactors hp) hne
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  refine ⟨fun i => x.factorization (q i),?_,?_⟩
  · intro i
    by_cases hp : q i ∈ x.primeFactors
    · exact (hx.2 _ hp).2
    have hz : x.factorization (q i) = 0 := by
      by_cases hh : (q i).Prime
      · exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hp (Nat.mem_primeFactors.mpr ⟨hh,hd,hx.1.pos.ne'⟩)
      exact Nat.factorization_eq_zero_of_not_prime _ hh
    exact hz.le.trans (Nat.zero_le _)
  · have he := product_on hx.1.pos sub
    unfold U at he
    rw [prod_image (fun i _ j _ hij => h.distinct i j hij)] at he
    exact he

theorem enforce (hp : Dyadic.Valid P) (hl : Listed vec n X)
    (hn : n ≤ 200) (hk : 3 ∣ K)
    (hi : rightInv n I) (hok : ∀ i : Fin n, inverseOK n (A i) I i)
    (hsize : ∀ i : Fin n, sizeOK n K (A i))
    (hrows : ∀ i : Fin n, rowOK n K vec (A i))
    (hbox : n.factorial * (2^E * K^(n-1)) < 2^P.b) :
    Separated X P.b E := by
  intro x y hx hy he
  obtain ⟨a,ha,hx'⟩ := hl.prod hx
  obtain ⟨b,hb,hy'⟩ := hl.prod hy
  let q := fun i : Fin n => (vec i).prime
  let j : Fin n := ⟨0,hl.pos⟩
  let L := logarithm (P.k+P.n) P.b (by unfold Param.n; omega)
  have hq (i : Fin n) : Odd (q i) := Nat.odd_iff.mpr (hl.odd i)
  have hh : (2^P.b).Coprime (L.f (q j)).natAbs := by
    have heq : q j = 3 := hl.first
    rw [heq]
    change (2^P.b).Coprime (↑(Q (P.k+P.n) 3):ℤ).natAbs
    rw [Int.natAbs_natCast]
    exact (Q_odd _).coprime_two_left.pow_left _
  have ht := smooth_separation L q hq (shifted n K A) j K (2^E)
    hh (det_nonzero hn hk hi hok) (rows_ok hp hq hrows) (size_le hsize)
    (by rw [Fintype.card_fin]; exact hbox) a b ha hb (by
      change (∏ i : Fin n, (vec i).prime ^ a i) ≡ (∏ i : Fin n, (vec i).prime ^ b i) [MOD _]
      rw [hx',hy']; exact he)
  rw [← hx',← hy',ht]

end Sun303516.Checker
#print axioms Sun303516.Checker.enforce
