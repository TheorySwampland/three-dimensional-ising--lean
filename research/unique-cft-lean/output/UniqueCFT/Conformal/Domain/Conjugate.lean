module

public import UniqueCFT.Conformal.Domain.OperatorIntegral
public import UniqueCFT.Conformal.Modular.Local

/-! A translated local operator smeared in physical time is still a
bounded commutant operator if every translation in the support is
spacelike to the chosen diamond. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (U : OneParameterUnitaryGroup E)

theorem orbit_joint : Continuous (fun p : ℝ × E => U.U p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  rw [Metric.continuousAt_iff']
  intro ε hε
  have ht := ((U.continuous p.2).comp continuous_fst).tendsto p
  filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos hε),
    Metric.tendsto_nhds.mp (continuous_snd.tendsto p) _ (half_pos hε)] with q hq hq'
  refine (dist_triangle _ (U.U q.1 p.2) _).trans_lt ?_
  rw [dist_eq_norm, ← map_sub, norm_orbit, ← dist_eq_norm]
  exact add_halves ε ▸ add_lt_add hq' hq

/-- Time conjugation followed by a fixed translation. The left and
right operators can be taken to be mutually inverse. -/
def translated (h : ℝ) (A T R : E →L[ℂ] E) : OperatorFamily E where
  op s := T.comp ((U.U (h * s)).comp (A.comp ((U.U (-(h * s))).comp R)))
  continuous x := by
    have hr : Continuous (fun s : ℝ => U.U (-(h * s)) (R x)) :=
      (U.continuous _).comp (by fun_prop : Continuous (fun s : ℝ => -(h * s)))
    exact T.continuous.comp ((orbit_joint U).comp
      ((continuous_const.mul continuous_id).prodMk (A.continuous.comp hr)))
  bound := ‖T‖ * (‖A‖ * ‖R‖)
  estimate s x := by
    simp only [ContinuousLinearMap.comp_apply, mul_assoc]
    refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_orbit]
    refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_orbit]
    exact R.le_opNorm _

variable {U} {W : Frame U} {Ω : E} {N : VonNeumannAlgebra E} {f : ℝ → ℝ}
    {h : ℝ} {A T R : E →L[ℂ] E}

/-- On the vacuum it suffices to apply the translated operator to the
original, unsmeared vector. -/
theorem window_mem_orbit (hv : ∀ t, U.U t Ω = Ω) (hr : R Ω = Ω)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (ht : ∀ s ∈ tsupport f, (translated U h A T R).op s ∈ N.commutant) :
    T (window U f h (A Ω)) ∈ Modular.complexOrbit N.commutant Ω := by
  let Y := translated U h A T R
  refine ⟨Y.average hf hc, Y.average_mem_commutant hf hc ht, Y.average_on_window hf hc ?_⟩
  intro s _
  simp only [Y, translated, ContinuousLinearMap.comp_apply, hr, hv]

/-- Only spacelike separation on the support of f is required. -/
def SpacelikeBox (W : Frame U) (N : VonNeumannAlgebra E) (Ω : E) (A : E →L[ℂ] E)
    (f : ℝ → ℝ) (h : ℝ) : Prop :=
  ∃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ, a₀ < a₁ ∧ b₀ < b₁ ∧ c₀ < c₁ ∧
    ∀ a ∈ Ioo a₀ a₁, ∀ b ∈ Ioo b₀ b₁, ∀ c ∈ Ioo c₀ c₁,
      ∃ R : E →L[ℂ] E, R Ω = Ω ∧
        ∀ s ∈ tsupport f, (translated U h A (W.move a b c) R).op s ∈ N.commutant

theorem SpacelikeBox.localOrbit (hs : SpacelikeBox W N Ω A f h)
    (hv : ∀ t, U.U t Ω = Ω) (hf : Continuous f) (hc : HasCompactSupport f)
    {M : ModularAction E} {L : ComplexAction M} (ho : L.orbit = Modular.complexOrbit N.commutant Ω) :
    W.LocalOrbit L (window U f h (A Ω)) := by
  obtain ⟨a₀, a₁, b₀, b₁, c₀, c₁, ha, hb, hc', hbox⟩ := hs
  refine ⟨a₀, a₁, b₀, b₁, c₀, c₁, ha, hb, hc', ?_⟩
  intro a h₁ b h₂ c h₃
  obtain ⟨R, hr, hR⟩ := hbox a h₁ b h₂ c h₃
  rw [ho]
  exact window_mem_orbit hv hr hf hc hR

end UniqueCFT.Diamond.Domain
end
