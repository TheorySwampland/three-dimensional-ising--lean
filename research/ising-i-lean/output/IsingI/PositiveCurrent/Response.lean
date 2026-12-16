module

public import IsingI.PositiveCurrent.Residual

/-! The response identities after removing marked components. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

omit [DecidableEq E] in
private theorem repMoment_pair_sum (f : V → ℝ) (D : Finset V) :
    g.repMoment f 0 2 D = ∑ i, ∑ j, f i * f j * g.repPair f i j D := by
  have hi (i j : V) :
      g.repPair f i j D = spinAvg fun σ => g.fieldWeight D f 2 0 σ *
        ((if i ∈ D then DSS.sgn (σ i) else 0) * (if j ∈ D then DSS.sgn (σ j) else 0)) := by
    by_cases h₁ : i ∈ D <;> by_cases h₂ : j ∈ D <;> simp [repPair, h₁, h₂, spinAvg]
  have hy (σ : V → Bool) :
      fieldY D f σ = ∑ i, f i * (if i ∈ D then DSS.sgn (σ i) else 0) := by
    simp [fieldY, mul_ite]
  simp only [repMoment, mul_zero, hi, spinAvg, hy, sq, div_eq_mul_inv,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- Two labels contribute the susceptibility, including the diagonal. -/
theorem repMass_variance (f : V → ℝ) (h : ℝ)
    (hc : g.ComponentIdentity f) (hr : g.ReplicaIdentity f) :
    g.repMass f h Finset.univ * bilinearSum Finset.univ f (g.fieldCov f h) =
      2 * conv (g.connMoment f 0 2) (g.repMass f h) Finset.univ := by
  have he : conv (g.connMoment f 0 2) (g.repMass f h) =
      conv (g.repMoment f h 0) (g.repMoment f 0 2) := by
    rw [repMass, conv_comm (g.repMoment f h 0), ← conv_assoc, ← hc.second, conv_comm]
  rw [he, bilinearSum, Finset.mul_sum]
  simp only [Finset.mul_sum, mul_left_comm (g.repMass f h Finset.univ) (f _ * f _), ← hr.cov]
  simp only [conv, g.repMoment_pair_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S _ => ?_
  ring

/-- Before normalization, the covariance is the weighted spin pair in
the zero-field remainder. -/
theorem residual_cov (f : V → ℝ) (h : ℝ)
    (hr : g.ReplicaIdentity f) {W : Finset V → ℝ}
    (hs : conv (g.repMoment f 0 0) W = g.repMoment f h 0) (i j : V) :
    ∑ D, g.residualWeight f h W D * g.domainCorr i j D = g.fieldCov f h i j := by
  apply mul_left_cancel₀ (g.repMass_pos f h Finset.univ).ne'
  rw [g.residualWeight_sum_mul, ← hr.cov]
  have he : (fun D => g.repMass f 0 D * g.domainCorr i j D) =
      (2 : ℝ) • conv (g.repMoment f 0 0) (g.repPair f i j) :=
    funext fun D => (hr.pair i j D).symm
  rw [he, conv_smul_left, Pi.smul_apply, smul_eq_mul, conv_comm (g.repMoment f 0 0),
    conv_assoc, hs, conv_comm]

/-- The connected four-label mass is one quarter of the zero-field
fourth deficit in the doubled interaction. -/
theorem repMass_fourth (f : V → ℝ) (hc : g.ComponentIdentity f)
    (hr : g.ReplicaIdentity f) :
    (fun D => g.repMass f 0 D * g.domainDeficit f D) =
      (4 : ℝ) • conv (g.connMoment f 0 4) (g.repMass f 0) := by
  have he : conv (conv (g.connMoment f 0 2) (g.repMoment f 0 2)) (g.repMoment f 0 0) =
      conv (g.repMoment f 0 2) (g.repMoment f 0 2) := by
    rw [conv_comm (g.connMoment f 0 2), conv_assoc, ← hc.second]
  funext D
  rw [← hr.fourth, hc.fourth, conv_add_left, conv_smul_left, he, conv_assoc]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, repMass]
  ring

theorem residual_fourth (f : V → ℝ) (h : ℝ) (hc : g.ComponentIdentity f)
    (hr : g.ReplicaIdentity f) {W : Finset V → ℝ}
    (hs : conv (g.repMoment f 0 0) W = g.repMoment f h 0) :
    g.repMass f h Finset.univ *
      (∑ D, g.residualWeight f h W D * g.domainDeficit f D) =
      4 * conv (g.connMoment f 0 4) (g.repMass f h) Finset.univ := by
  rw [g.residualWeight_sum_mul, g.repMass_fourth f hc hr, conv_smul_left, Pi.smul_apply,
    smul_eq_mul, conv_assoc, g.repMass_split f h hs]

/-- The first two nonzero terms in the marked component account for
the entire susceptibility and the averaged fourth deficit. -/
theorem residual_gap (f : V → ℝ) (h : ℝ) (hf : ∀ i, 0 ≤ f i) (hh : 0 ≤ h)
    (hc : g.ComponentIdentity f) (hr : g.ReplicaIdentity f) {W : Finset V → ℝ}
    (hs : conv (g.repMoment f 0 0) W = g.repMoment f h 0) :
    h^3 / 3 * (∑ D, g.residualWeight f h W D * g.domainDeficit f D) ≤
      g.fieldMean f h - h * bilinearSum Finset.univ f (g.fieldCov f h) := by
  have hm : g.repMass f h Finset.univ * g.fieldMean f h =
      conv (g.connMoment f h 1) (g.repMass f h) Finset.univ := by
    rw [← hr.mean, hc.first, conv_assoc]
    rfl
  have ht := conv_mono_left (g.connMoment_first_lower f hf h hh)
    (show 0 ≤ g.repMass f h from fun D => (g.repMass_pos f h D).le) Finset.univ
  rw [conv_add_left, conv_smul_left, conv_smul_left, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul] at ht
  apply le_of_mul_le_mul_left _ (g.repMass_pos f h Finset.univ)
  rw [mul_sub, mul_left_comm _ (h^3 / 3), mul_left_comm _ h,
    g.residual_fourth f h hc hr hs, hm, g.repMass_variance f h hc hr]
  linarith only [ht]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
