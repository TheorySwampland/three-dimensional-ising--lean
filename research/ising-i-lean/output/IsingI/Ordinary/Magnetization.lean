module

public import IsingI.Ordinary.Basic
public import IsingI.Wire.Basic
import IsingI.Ordinary.Switch
import NonGaussianQFT.Current.Expansion
import NonGaussianQFT.Current.Connectivity

/-! From the large-field limit on one wire to a ratio of odd and even
source sums on the same induced graph. -/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent FiniteSpin Filter
open scoped Topology

private theorem scaled_spin_limit (u : ℝ) (hu : u = 1 ∨ u = -1) :
    Tendsto (fun t : ℝ => 2 * Real.exp (-t) * Real.exp (t * u)) atTop (𝓝 (1 + u)) := by
  rcases hu with rfl | rfl
  · simp only [mul_one, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    norm_num
  · have he := Real.tendsto_exp_neg_atTop_nhds_zero
    simpa only [mul_neg_one, add_neg_cancel, mul_zero] using (he.const_mul 2).mul he

variable {V E : Type}

/-- Cancel the largest exponential factor separately at each wired site.
Either sign can be passed to the limit, also for overlapping wires. -/
theorem tendsto_scaledField (W : Finset V) (σ : V → Bool) (c : ℝ) (hc : c = 1 ∨ c = -1) :
    Tendsto (fun t : ℝ => (2 * Real.exp (-t)) ^ W.card *
      Real.exp (∑ i ∈ W, t * (c * DSS.sgn (σ i)))) atTop
      (𝓝 (∏ i ∈ W, (1 + c * DSS.sgn (σ i)))) := by
  have hs (i : V) : c * DSS.sgn (σ i) = 1 ∨ c * DSS.sgn (σ i) = -1 := by
    rcases hc with rfl | rfl <;> cases σ i <;> simp [DSS.sgn]
  simpa only [Real.exp_sum, Finset.prod_mul_distrib, Finset.prod_const, mul_pow] using
    tendsto_finsetProd W (fun i _ => scaled_spin_limit _ (hs i))

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem mass_ordinaryCoupling (g : Graph V E) (D : Finset V) (σ : V → Bool) :
    DSS.mass (ordinaryCoupling g D) 0 σ =
      boltzmann (g.edges D) (edgeExponents g.left g.right) g.coupling σ := by
  simp only [DSS.mass, DSS.hamiltonian, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, ordinaryCoupling, Finset.sum_mul, boltzmann]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := V)) (t := g.edges D)]
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq', edgeExponents, monomial_add,
    monomial_single, mul_assoc]
  rfl

omit [Fintype V] in
private theorem source_cast (S : Finset V) (i : V) :
    ((∑ j ∈ S, (Pi.single j 1 : V → ℕ)) i : ZMod 2) = Wire.src S i := by
  simp only [Finset.sum_apply, Nat.cast_sum, Wire.src, Current.vertex, Pi.single_apply,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- The full spin sum with an insertion and a wire subset, including all
powers from repeated labels, is a current partition function. -/
theorem sum_source_monomial (g : Graph V E) (D S : Finset V) (p : V → ℕ) :
    (∑ σ, DSS.mass (ordinaryCoupling g D) 0 σ * (∏ i ∈ S, DSS.sgn (σ i)) *
      monomial p σ) = (2 : ℝ)^Fintype.card V *
        g.Z D (Wire.src S + (fun i => (p i : ZMod 2))) := by
  have he := g.numerator_eq_Z D ((∑ j ∈ S, (Pi.single j 1 : V → ℕ)) + p)
  simp only [numerator, monomial_add, monomial_sum, monomial_single, Pi.add_apply,
    Nat.cast_add, source_cast] at he
  simp only [mass_ordinaryCoupling, mul_assoc]
  exact he

/-- Two wire subsets can overlap. Addition of their sources automatically
cancels each common vertex modulo two. -/
theorem sum_source_pair (g : Graph V E) (D S U : Finset V) :
    (∑ σ, DSS.mass (ordinaryCoupling g D) 0 σ * (∏ i ∈ S, DSS.sgn (σ i)) *
      (∏ i ∈ U, DSS.sgn (σ i))) =
      (2 : ℝ)^Fintype.card V * g.Z D (Wire.src S + Wire.src U) := by
  have he := sum_source_monomial g D S (∑ j ∈ U, (Pi.single j 1 : V → ℕ))
  simp only [monomial_sum, monomial_single, source_cast] at he
  exact he

/-- Every current has even total boundary, even on an induced graph
containing isolated sites. -/
theorem Z_zero_of_odd (g : Graph V E) (D : Finset V) (p : Source V)
    (hp : (∑ i, p i) ≠ 0) : g.Z D p = 0 := by
  refine Finset.sum_eq_zero fun n _ => ?_
  have hne : g.source n ≠ p := by
    rintro rfl
    exact hp (g.sum_source_eq_zero fun _ _ => by simp)
  exact ite_eq_right hne

theorem sum_wire_src (S : Finset V) : (∑ i, Wire.src S i) = (S.card : ZMod 2) := by
  simp only [Wire.src, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp [Current.vertex, Pi.single_apply]

private theorem restrict_source_parity (g : Graph V E) (D W : Finset V) (p : Source V) :
    (∑ S ∈ W.powerset, g.Z D (Wire.src S + p)) =
      ∑ S ∈ Wire.subs W (∑ i, p i), g.Z D (Wire.src S + p) := by
  symm
  apply Finset.sum_filter_of_ne
  intro S _ hs
  have he : (∑ i, (Wire.src S + p) i) = 0 := by
    by_contra hn
    exact hs (Z_zero_of_odd g D _ hn)
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_wire_src] at he
  have h := congrArg (· + ∑ i, p i) he
  simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using h

private theorem scaled_mass_limit (J : V → V → ℝ) (W : Finset V) (σ : V → Bool) :
    Tendsto (fun t : ℝ => (2 * Real.exp (-t)) ^ W.card * DSS.mass J (ordinaryField t W) σ)
      atTop (𝓝 (DSS.mass J 0 σ * ∏ i ∈ W, (1 + DSS.sgn (σ i)))) := by
  have hs : Tendsto (fun t : ℝ => (2 * Real.exp (-t)) ^ W.card *
      Real.exp (∑ i ∈ W, t * DSS.sgn (σ i))) atTop (𝓝 (∏ i ∈ W, (1 + DSS.sgn (σ i)))) := by
    simpa only [one_mul] using tendsto_scaledField W σ 1 (Or.inl rfl)
  apply (hs.const_mul (DSS.mass J 0 σ)).congr'
  filter_upwards with t
  have h := DSS.hamiltonian_field_add J 0 (ordinaryField t W) σ
  rw [zero_add] at h
  simp only [ordinaryField, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at h
  rw [DSS.mass, DSS.mass, h, Real.exp_add, mul_left_comm]

/-- The parity of the extra insertion fixes the surviving wire sector. -/
theorem tendsto_ordinary_source_sum (g : Graph V E) (D W : Finset V) (p : V → ℕ) :
    Tendsto (fun t : ℝ => (2 * Real.exp (-t)) ^ W.card *
      ∑ σ, DSS.mass (ordinaryCoupling g D) (ordinaryField t W) σ * monomial p σ)
      atTop (𝓝 ((2 : ℝ) ^ Fintype.card V *
        ∑ S ∈ Wire.subs W (∑ i, (p i : ZMod 2)), g.Z D (Wire.src S + (fun i => (p i : ZMod 2))))) := by
  rw [← restrict_source_parity]
  have he :
      (∑ σ, DSS.mass (ordinaryCoupling g D) 0 σ * (∏ i ∈ W, (1 + DSS.sgn (σ i))) * monomial p σ) =
        (2 : ℝ) ^ Fintype.card V *
        ∑ S ∈ W.powerset, g.Z D (Wire.src S + (fun i => (p i : ZMod 2))) := by
    simp only [Finset.prod_one_add, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => sum_source_monomial g D S p
  rw [← he]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  exact tendsto_finsetSum _ fun σ _ =>
    (scaled_mass_limit (ordinaryCoupling g D) W σ).mul_const (monomial p σ)

/-- Wiring a set by a diverging positive field yields the ratio of the
odd sector with an extra insertion to the even vacuum sector. -/
theorem tendsto_ordinaryMean (g : Graph V E) (D W : Finset V) (w : V) :
    Tendsto (fun t : ℝ => DSS.mean (ordinaryCoupling g D) (ordinaryField t W) w)
      atTop (𝓝 ((∑ S ∈ Wire.subs W 1, g.Z D (Wire.src S + Current.vertex w)) /
        (∑ S ∈ Wire.subs W 0, g.Z D (Wire.src S)))) := by
  have hden := tendsto_ordinary_source_sum g D W 0
  simp only [monomial_zero, mul_one, Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero,
    ← Pi.zero_def, add_zero] at hden
  have hnum := tendsto_ordinary_source_sum g D W (Pi.single w 1)
  have he : (fun i => ((Pi.single w 1 : V → ℕ) i : ZMod 2)) = Current.vertex w := by
    funext i
    simp only [Pi.single_apply, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Current.vertex]
  have hs : (∑ i, Current.vertex w i) = 1 := by simp [Current.vertex, Pi.single_apply]
  simp only [monomial_single, he, hs] at hnum
  have hc : 0 < (2 : ℝ)^Fintype.card V := by positivity
  have h := hnum.div hden (mul_pos hc (ordinaryDen_pos g D W)).ne'
  rw [mul_div_mul_left _ _ hc.ne'] at h
  apply h.congr'
  filter_upwards with t
  rw [Pi.div_apply, mul_div_mul_left _ _ (by positivity)]
  simp only [DSS.mean, DSS.average, DSS.part, DSS.sgn, FiniteSpin.sign]
  congr! 3

/-- A uniform magnetization bound transfers to the single-wire ratio. -/
theorem ordinaryRatio_le (g : Graph V E) (D W : Finset V) (w : V) (M : ℝ)
    (hm : ∀ t : ℝ, 0 ≤ t → DSS.mean (ordinaryCoupling g D) (ordinaryField t W) w ≤ M) :
    (∑ S ∈ Wire.subs W 1, g.Z D (Wire.src S + Current.vertex w)) /
      (∑ S ∈ Wire.subs W 0, g.Z D (Wire.src S)) ≤ M :=
  le_of_tendsto (tendsto_ordinaryMean g D W w) ((eventually_ge_atTop 0).mono hm)

end IsingI.BoxHit
end
