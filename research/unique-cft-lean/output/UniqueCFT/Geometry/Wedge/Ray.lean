module

public import UniqueCFT.Geometry.Wedge.Ratio
public import UniqueCFT.Geometry.Wedge.Scale

/-!
# A single modular limit forces covariance of a profile translation

The P and Q corners can move without either modular flow converging.
Their ratio is exact on every background. The remaining two corners
are represented by C and Y respectively.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Filter MeasureTheory
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Corner

/-- The four limiting vectors at one fixed geometry and time, with
matrix approximations in all four corners. -/
def Four (Ω y c q p e : H) (K : ℝ) (η : ℕ → ℝ) : Prop :=
  ∃ (Y C Q P : ℕ → H), Tendsto Y atTop (𝓝 y) ∧ Tendsto C atTop (𝓝 c) ∧
    Tendsto Q atTop (𝓝 q) ∧ Tendsto P atTop (𝓝 p) ∧
    ∀ᶠ m in atTop, Nonempty (Witness Ω (Y m) (C m) e (dist (Q m) (P m)) K (η m))

theorem Four.compare {Ω y c x z e : H} {K : ℝ} {η : ℕ → ℝ} {P Q T : Motion H}
    (h : Four Ω y c (Q x) (P z) e K η) (hr : P⁻¹ * Q = T) :
    Comparison Ω y c e (dist (T x) z) K η := by
  obtain ⟨Y, C, q, p, hY, hC, hq, hp, hw⟩ := h
  have he : dist (T x) z = dist (Q x) (P z) := by
    rw [← hr, ← P.isometry.dist_eq ((P⁻¹ * Q) x) z]
    change dist (P (P.symm (Q x))) (P z) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [he]
  exact ⟨Y, C, fun m => dist (q m) (p m), hY, hC, hq.dist hp, hw⟩

end Corner

variable [CompleteSpace H] {S : System H} {f : Profile}

/-- Modular action of the cut, or equivalently the opposite signed time
on the exterior corner. -/
def System.atCut (S : System H) (f : Profile) (t : ℝ) : Motion H :=
  S.modular.boost (S.net.cut f) (Real.exp t)

theorem CutData.relative (D : CutData S) {K : ℝ} (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ K) {g : Profile} (hc : Continuous g) (hg : Subquadratic g)
    (t : ℝ) :
    (S.atCut g t)⁻¹ * S.atCut (f+g) t = (S.flow f).delayed t := by
  rw [System.atCut, System.atCut, D.ratio hf hb hc hg (Real.exp_pos _)]
  simp only [Flow.delayed, delay, Real.exp_neg]

/-- Assumptions involving matrices, the information cost and the
unmodified geometric corner. No profile ratio or group law for a
limiting modified corner is among these assumptions. -/
structure Ray (S : System H) (A : Flow (Motion H)) (f : Profile) (μ : Measure ℝ) where
  background : ℕ → Profile
  continuous : ∀ j, Continuous (background j)
  growth : ∀ j, Subquadratic (background j)
  interior : Set H
  exterior : Set H
  interior_dense : Dense interior
  exterior_dense : Dense exterior
  Y : ℕ → Flow (Motion H)
  C : ℕ → ℝ → Motion H
  limit : ∀ t, StrongLimit (fun j => C j t) atTop (A t)
  weight : ℝ → ℝ≥0∞
  defect : ℕ → ℕ → ℝ → ℝ
  positive : ∀ᵐ t ∂μ, 0 < weight t
  measurable : ∀ j m, Measurable (fun t => weight t * (ENNReal.ofReal (defect j m t))^2)
  cost : (∑' j, liminf
    (fun m => ∫⁻ t, weight t * (ENNReal.ofReal (defect j m t))^2 ∂μ) atTop) ≠ ∞
  matrix : ∀ t, ∀ x ∈ interior, ∀ z ∈ interior, ∀ e ∈ exterior,
    ∃ K, 0 ≤ K ∧ ∀ᶠ j in atTop,
      Corner.Four S.modular.vacuum (Y j t x) (C j t z)
        (S.atCut (f+background j) t x) (S.atCut (background j) t z) e K
        (fun m => defect j m t)

theorem Ray.scale {μ : Measure ℝ} [μ.IsAddLeftInvariant] [μ.IsOpenPosMeasure]
    {A : Flow (Motion H)} (R : Ray S A f μ) (D : CutData S)
    (hA : StronglyContinuous A) (hE : StronglyContinuous (S.flow f))
    {K : ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ K) (t z : ℝ) :
    A t * S.flow f z = S.flow f (Real.exp t*z) * A t := by
  have hp (s : ℝ) : Corner.Paired S.modular.vacuum R.interior R.exterior
      (fun j => R.Y j s) (fun j => R.C j s) ((S.flow f).delayed s)
      (fun j m => R.defect j m s) := by
    intro x hx y hy e he
    obtain ⟨k, hk, hm⟩ := R.matrix s x hx y hy e he
    refine ⟨k, hk, hm.mono fun j hj => ?_⟩
    exact hj.compare (D.relative hf hb (R.continuous j) (R.growth j) s)
  exact Flow.scale_of_delayed (Corner.law R.interior_dense R.exterior_dense
    R.limit hA hE.delayed hp R.positive R.measurable R.cost) t z

end UniqueCFT.Geometry.Wedge
end
