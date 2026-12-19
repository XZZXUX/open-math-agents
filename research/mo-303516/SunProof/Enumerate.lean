import SunProof.Patterns

/-!
A certificate gives the index and prime of one failed test per rejected
row. Neither the list of admissible factors nor any claimed rejection is
trusted. They are checked by reduction and the lemmas below.
-/
namespace Sun303516.Sieve
open Nat Finset

def products : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let rest := products ps
    rest ++ rest.map (fun z => p*z)

theorem products_complete (qs : List ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, p ∈ qs) :
    (∏ p ∈ S, p) ∈ products qs := by
  induction qs generalizing S with
  | nil =>
    have he : S = ∅ := Finset.eq_empty_of_forall_notMem (fun p h => by simpa using hs p h)
    simp [he,products]
  | cons q qs ih =>
    rw [products,List.mem_append]
    by_cases hq : q ∈ S
    · right
      refine List.mem_map.mpr ⟨∏ p ∈ S.erase q, p, ih _ ?_, ?_⟩
      · intro p hp
        obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hp
        exact (List.mem_cons.mp (hs p hp)).resolve_left hne
      · exact Finset.mul_prod_erase S (fun t : ℕ => t) hq
    · left
      refine ih S ?_
      intro p hp
      exact (List.mem_cons.mp (hs p hp)).resolve_left (fun he => hq (he ▸ hp))

def primes (b : ℕ) : List ℕ :=
  (List.range (b+1)).filter (fun p => decide (p.Prime ∧ p ≠ 2))

def same (w i : ℕ) (r : List ℕ) (a : ℕ) : Bool :=
  if i = 0 then true
  else (a % 2^min 3 (w-i)) == ((r[0]?.getD 0) % 2^min 3 (w-i))

def options (B w i : ℕ) (ps r : List ℕ) :=
  (products (ps.filter fun p => forced B p i r)).filter (same w i r)

variable {B w J x y i j n p : ℕ} {s : ℕ → ℕ}

theorem Parts.options (h : Parts B w J x y s) (hi : i ≤ J) (ps : List ℕ)
    (hps : ps = primes (B*2^i)) : s i ∈ Sieve.options B w i ps (row s i) := by
  rw [Sieve.options,List.mem_filter]
  constructor
  · have he := Nat.prod_primeFactors_of_squarefree (h.fact i hi).1
    rw [← he]
    refine products_complete _ _ ?_
    intro p hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hd' := hd.trans (h.divisor hi)
    have hn : p ≠ 2 := by rintro rfl; exact (h.odd hi).not_two_dvd_nat hd'
    have hb := h.chain.bounds i hi p hpr hd'
    rw [List.mem_filter,hps,primes,List.mem_filter,List.mem_range]
    exact ⟨⟨by omega,decide_eq_true ⟨hpr, hn⟩⟩,h.forced (by omega) hpr hn hi hd'⟩
  · by_cases he : i = 0
    · simp [same,he]
    rw [same,if_neg he,beq_iff_eq,row_get _ (Nat.pos_of_ne_zero he)]
    have h₀ := h.residue (i:=0) (by omega)
    rw [Nat.sub_zero] at h₀
    have hle : min 3 (w-i) ≤ min 3 w := min_le_min le_rfl (Nat.sub_le _ _)
    exact (h.residue hi).trans (h₀.of_dvd (Nat.pow_dvd_pow 2 hle)).symm

/-- A nonzero advice code is (p times 16) plus either the forced
index, or 15 for a test on every projective parameter. -/
def reject (B code : ℕ) (r : List ℕ) : Bool :=
  let p := code / 16
  let j := code % 16
  if p ≤ 2 then false
  else if ¬ p.Prime then false
  else if j = 15 then !(localOK B p r)
  else if j < r.length ∧ (r[j]?.getD 0) % p = 0 then !(forced B p j r)
  else false

theorem Parts.accepted (h : Parts B w J x y s) (hn : n ≤ J+1)
    (code : ℕ) : reject B code (row s n) = false := by
  unfold reject
  dsimp only
  generalize hp : code / 16 = p
  generalize hj : code % 16 = j
  split
  · rfl
  next hge =>
    split
    · rfl
    next hpr =>
      have hp' := not_not.mp hpr
      have h2 : p ≠ 2 := by omega
      split
      · rw [h.local_test hn hp' h2]; rfl
      · split
        next hj' =>
          rw [row_len] at hj'
          have hd := hj'.2
          rw [row_get s hj'.1] at hd
          have hdiv := dvd_trans (Nat.dvd_of_mod_eq_zero hd) (h.divisor (i:=j) (by omega))
          rw [h.forced hn hp' h2 (by omega : j ≤ J) hdiv]; rfl
        · rfl

def validate (B : ℕ) (r kept : List ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: others, code :: tail =>
    (if code = 0 then kept.contains a else reject B code (r ++ [a])) &&
      validate B r kept others tail

theorem validate_sound {r keep as hints : List ℕ} {a : ℕ}
    (hv : validate B r keep as hints = true)
    (ha : a ∈ as)
    (safe : ∀ code : ℕ, reject B code (r ++ [a]) = false) : a ∈ keep := by
  induction as generalizing hints with
  | nil => simp at ha
  | cons t ts ih =>
    cases hints with
    | nil => simp [validate] at hv
    | cons c cs =>
      rw [validate,Bool.and_eq_true] at hv
      rcases List.mem_cons.mp ha with h|h
      · subst t
        have hhead := hv.1
        split at hhead
        · exact List.contains_iff_mem.mp hhead
        · rw [safe] at hhead; contradiction
      · exact ih hv.2 h

structure Line where
  prefixRow : List ℕ
  kept : List ℕ
  hints : List ℕ

def inputs (lines : List Line) := lines.map Line.prefixRow
def outputs (lines : List Line) :=
  lines.flatMap fun L => L.kept.map fun a => L.prefixRow ++ [a]

def valid (B w i : ℕ) (ps : List ℕ) (lines : List Line) :=
  lines.all fun L => validate B L.prefixRow L.kept (options B w i ps L.prefixRow) L.hints

theorem advance {ps : List ℕ} {lines : List Line}
    (hp : ps = primes (B*2^i)) (hv : valid B w i ps lines = true)
    (h : Parts B w J x y s) (hi : i ≤ J)
    (hr : row s i ∈ inputs lines) : row s (i+1) ∈ outputs lines := by
  obtain ⟨L,hL,hrow⟩ := List.mem_map.mp hr
  have ht := List.all_eq_true.mp hv L hL
  rw [hrow] at ht
  have ha := validate_sound ht (h.options hi ps hp) (by
    intro c
    rw [← row_step]
    exact h.accepted (by omega) c)
  exact List.mem_flatMap.mpr ⟨L,hL,List.mem_map.mpr ⟨s i,ha,by rw [hrow,row_step]⟩⟩

theorem final_row (h : Parts B w J x y s) (hb : B ≤ 8) (hj : 4 ≤ J)
    (he : row s (J+1) = List.replicate (J+1) 1) : False := by
  have hy := h.chain.pos
  have hx := h.chain.odd.pos
  apply all_squares_impossible h.chain.cop (fun i => x+y/2^i) (by simp; omega)
    (h.odd (by omega)) (fun p hp hd => (h.chain.bounds _ (by omega) p hp hd).trans (by simpa))
    (fun i hi => h.eqn (by omega))
  intro i hi
  have hsi := row_get s (i:=i) (n:=J+1) (by omega)
  rw [he,List.getElem?_replicate] at hsi
  simp [show i < J+1 by omega] at hsi
  obtain ⟨z,hz⟩ := (h.fact i (by omega)).2
  rw [← hsi,mul_one] at hz
  exact ⟨z,hz.symm⟩

end Sun303516.Sieve
#print axioms Sun303516.Sieve.advance
#print axioms Sun303516.Sieve.final_row
