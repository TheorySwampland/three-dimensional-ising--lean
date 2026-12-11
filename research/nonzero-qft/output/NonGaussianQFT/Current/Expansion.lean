module

public import NonGaussianQFT.Current.Basic
public import NonzeroQFT.BalancedLowerSimonExpansion

/-!
# Single-current expansion on an induced graph

Each edge contributes one of three terms to the Boltzmann factor, indexed
by the empty, odd and positive even classes. Setting the coupling to zero
off the induced graph forces those edges to be empty. Summation over all
spins then enforces the prescribed boundary, including at isolated sites.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

open FiniteSpin
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- An exponent-one insertion gives the sign of the spin at that vertex. -/
theorem monomial_single (x : V) (σ : V → Bool) :
    monomial (Pi.single x 1) σ = sign (σ x) := by
  unfold monomial
  rw [Finset.prod_eq_single x]
  · simp
  · intro y _ hy
    simp [Pi.single_eq_of_ne hy]
  · simp

omit [DecidableEq V] in
private theorem exp_eq_sum_edgeWeight (k : ℝ) (p : V → ℕ) (σ : V → Bool) :
    Real.exp (k * monomial p σ) =
      ∑ i : Fin 3, edgeWeight k i * monomial (i.val • p) σ := by
  have h : monomial p σ * monomial p σ = 1 := by
    rw [← sq, ← sq_abs, monomial_abs, one_pow]
  rw [exp_mul_monomial, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl, zero_smul,
    one_smul, two_nsmul, monomial_add, h]
  simp [edgeWeight]
  ring

private theorem sum_monomial_add (p q : V → ℕ) :
    (∑ σ : V → Bool, monomial (p + q) σ) =
      if (fun v => (p v : ZMod 2)) = (fun v => (q v : ZMod 2))
      then (2 : ℝ) ^ Fintype.card V else 0 := by
  have hsign (m n : ℕ) : (∑ b : Bool, sign b ^ (m + n)) =
      if (m : ZMod 2) = (n : ZMod 2) then (2 : ℝ) else 0 := by
    have he : (m : ZMod 2) = (n : ZMod 2) ↔ Even (m + n) := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.even_iff]
      omega
    rw [if_congr he rfl rfl]
    rcases Nat.even_or_odd (m + n) with h | h
    · norm_num [Fintype.sum_bool, sign, h, h.neg_one_pow]
    · norm_num [Fintype.sum_bool, sign, h, h.neg_one_pow]
  unfold monomial
  rw [← Fintype.prod_sum (κ := fun _ : V => Bool) (fun v b => sign b ^ (p + q) v)]
  simp only [Pi.add_apply, hsign, Fintype.prod_ite_zero, Finset.prod_const,
    Finset.card_univ, funext_iff]

omit [Fintype V] in
private theorem cast_single (x v : V) :
    ((Pi.single x (1 : ℕ) : V → ℕ) v : ZMod 2) = Current.vertex x v := by
  simp [Current.vertex, Pi.single_apply, Nat.cast_ite]

namespace Graph

variable (g : Graph V E)

/-- The endpoint degrees count two incidences for a loop. -/
private def degree (n : State E) : V → ℕ :=
  ∑ e, (n e).val • edgeExponents g.left g.right e

omit [Fintype V] [DecidableEq E] in
private theorem cast_degree (n : State E) :
    (fun v => (g.degree n v : ZMod 2)) = g.source n := by
  funext v
  simp only [degree, Finset.sum_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul, Nat.cast_id, Nat.cast_sum, Nat.cast_mul, edgeExponents,
    Pi.add_apply, Nat.cast_add, cast_single,
    source, Current.boundary, parity]

omit [Fintype V] in
private theorem weight_eq_prod (D : Finset V) (n : State E) :
    g.weight D n = ∏ e, edgeWeight (if e ∈ g.edges D then g.coupling e else 0) (n e) := by
  have h (e : E) (i : Fin 3) :
      edgeWeight (if e ∈ g.edges D then g.coupling e else 0) i =
        if i ≠ 0 → e ∈ g.edges D then edgeWeight (g.coupling e) i else 0 := by
    by_cases he : e ∈ g.edges D
    · simp [he]
    · fin_cases i <;> simp [he, edgeWeight]
  simp_rw [h]
  rw [Fintype.prod_ite_zero]
  simp [weight, Finset.subset_iff]

private theorem boltzmann_eq_sum_weight (D : Finset V) (σ : V → Bool) :
    boltzmann (g.edges D) (edgeExponents g.left g.right) g.coupling σ =
      ∑ n : State E, g.weight D n * monomial (g.degree n) σ := by
  have hD : (∑ e ∈ g.edges D, g.coupling e * monomial (edgeExponents g.left g.right e) σ) =
      ∑ e, (if e ∈ g.edges D then g.coupling e else 0) *
        monomial (edgeExponents g.left g.right e) σ := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  rw [boltzmann, hD, Real.exp_sum]
  simp_rw [exp_eq_sum_edgeWeight]
  rw [Fintype.prod_sum (κ := fun _ : E => Fin 3)]
  simp only [Finset.prod_mul_distrib, weight_eq_prod, degree, monomial_sum]

/-- The sum of all spin configurations supplies a factor of two per vertex
for each current whose boundary is the prescribed insertion modulo two. -/
theorem numerator_eq_Z (D : Finset V) (p : V → ℕ) :
    numerator (g.edges D) (edgeExponents g.left g.right) g.coupling p =
      (2 : ℝ) ^ Fintype.card V * g.Z D (fun v => (p v : ZMod 2)) := by
  simp only [numerator, boltzmann_eq_sum_weight, Finset.sum_mul, mul_assoc, ← monomial_add]
  rw [Finset.sum_comm, Z, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.mul_sum, sum_monomial_add, cast_degree]
  simp [mass, mul_ite, mul_comm]

/-- The sourceless current partition sum normalizes every spin monomial. -/
theorem Z_div_eq_expectation (D : Finset V) (p : V → ℕ) :
    g.Z D (fun v => (p v : ZMod 2)) / g.Z D 0 =
      expectation (g.edges D) (edgeExponents g.left g.right) g.coupling p := by
  rw [expectation, numerator_eq_Z, numerator_eq_Z]
  simp only [Pi.zero_apply, Nat.cast_zero, ← Pi.zero_def]
  exact (mul_div_mul_left _ _ (by positivity)).symm

/-- The two-source ratio is the spin two-point function, also for coincident sites. -/
theorem corr_eq_expectation (D : Finset V) (x y : V) :
    g.corr D x y = expectation (g.edges D) (edgeExponents g.left g.right) g.coupling
      (Pi.single x 1 + Pi.single y 1) := by
  rw [corr, ← Z_div_eq_expectation]
  simp only [pair, Pi.add_apply, Nat.cast_add, cast_single]
  rfl

/-- The four-source ratio is the four-spin expectation with repeated sites allowed. -/
theorem Z_pair_pair_div_eq_expectation (D : Finset V) (a b c d : V) :
    g.Z D (pair a b + pair c d) / g.Z D 0 =
      expectation (g.edges D) (edgeExponents g.left g.right) g.coupling
        ((Pi.single a 1 + Pi.single b 1) + (Pi.single c 1 + Pi.single d 1)) := by
  rw [← Z_div_eq_expectation]
  simp only [pair, Pi.add_apply, Nat.cast_add, cast_single]
  rfl

/-- Adding vertices and their induced ferromagnetic interactions increases
the two-point function. No membership of the two sites is required. -/
theorem corr_mono {D D' : Finset V} (h : D ⊆ D') (x y : V) :
    g.corr D x y ≤ g.corr D' x y := by
  rw [corr_eq_expectation, corr_eq_expectation]
  apply expectation_mono _ _ _ (fun e _ => g.nonneg e)
  intro e he
  obtain ⟨hl, hr⟩ := g.mem_edges.mp he
  exact g.mem_edges.mpr ⟨h hl, h hr⟩

end Graph
end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
