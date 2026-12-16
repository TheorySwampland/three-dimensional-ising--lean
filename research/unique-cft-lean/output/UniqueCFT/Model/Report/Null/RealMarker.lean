module

public import UniqueCFT.Model.Report.Null.PosteriorNear
public import UniqueCFT.Model.Report.Null.ReadContinuous
public import UniqueCFT.Model.Report.Null.LevelFixed
public import UniqueCFT.Lattice.Report.Null.Continuous
public import UniqueCFT.Lattice.Report.Null.Resampling.RegularSpan
public import UniqueCFT.Lattice.Report.Arc.Divergence
public import UniqueCFT.Lattice.Report.Projection.Transport

/-! At the real base, the nilpotent correction vanishes. Diagonal
propagation on every spherical level gives preservation of the full
invisible space and an unperturbed normalized marker. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level symmetricProjection)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical Topology TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)

private theorem grounded {A : Type} [CommRing A] [Algebra ℝ A] (B : Base A)
    {V W : Type} [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    (f : V →ₗ[A] W) : B.Small 1 (f-f) := by
  rw [sub_self]
  exact fun _ => Submodule.zero_mem _

private theorem fixed_zero {V : Type} [AddCommGroup V] [Module ℝ V] {x : V}
    {c : ℝ} (hc : c < 1) (he : x = c • x) : x = 0 := by
  have hh : (1-c) • x = 0 := by rw [sub_smul,one_smul,←he,sub_self]
  exact (smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hc.ne')

include h hs hk hf hn

theorem real_read_unit (d : ℝ) (hd : 0 < d) :
    radialRead hμ hcf hL hr a d (Arc.one P.menu.A) = 0 := by
  have he := stationary_coordinate hμ hcf h hs hk hf hL hr d (Arc.one P.menu.A)
  have ht : coarse (stationary_input hs hk hf) (Arc.one P.menu.A) = Arc.one P.menu.A :=
    Subtype.ext (funext fun x => D.input_reverse_const (stationary_input hs hk hf) 1 x)
  rw [ht] at he
  have hh : Real.exp (-Real.log (n:ℝ) * d) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
      (neg_neg_of_pos (Real.log_pos (by exact_mod_cast hn : 1 < (n:ℝ)))) hd)
  exact fixed_zero (V := ↥(level hcf.1 d))
    (x := radialRead hμ hcf hL hr a d (Arc.one P.menu.A)) hh he

theorem real_projected_unit :
    symmetricProjection hμ hcf 3 (radialRead hμ hcf hL hr a 3 (Arc.one P.menu.A)) = 0 := by
  rw [real_read_unit hμ hcf h hs hk hf hL hr hn 3 (by norm_num),map_zero]

theorem real_invisible (d : ℝ) (A : Type) [CommRing A] [Algebra ℝ A] :
    let J := (realMode hμ hcf h hs hk hf hL hr hn d).scalar A
    ∀ x, J.r (J.incl x) ∈ LinearMap.range J.incl := by
  let N := rapidNull (kernel w (encoded P μ K w a)) a
  let r := coarse (stationary_input hs hk hf)
  change ∀ x, r.baseChange A (N.subtype.baseChange A x) ∈ LinearMap.range (N.subtype.baseChange A)
  have he (f) : f ∈ N ↔ ∀ e, radialRead hμ hcf hL hr a e f = 0 :=
    coordinates_iff hμ hcf h hL hr (h.realized.lawful hL w a) f
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul c f =>
    have hm : r f.val ∈ N := by
      refine (he _).mpr fun e => ?_
      unfold r
      rw [stationary_coordinate hμ hcf h hs hk hf hL hr,
        (he _).mp f.property,smul_zero]
    exact ⟨c ⊗ₜ[ℝ] (⟨r f.val,hm⟩ : ↥N),rfl⟩
  | add x y hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy

theorem real_marker (d : ℝ) {A : Type} [CommRing A] [Algebra ℝ A] (B : Base A)
    (hB : B.order = 1) :
    ∃ Q : System B ((realMode hμ hcf h hs hk hf hL hr hn d).scalar A),
      Q.R = (coarse (stationary_input hs hk hf)).baseChange A ∧
      Q.σ = (rapidNull (kernel w (encoded P μ K w a)) a).subtype.baseChange A ∧
      ∃ m : Marker Q, m.L = (radialRead hμ hcf hL hr a d).baseChange A := by
  let J := (realMode hμ hcf h hs hk hf hL hr hn d).scalar A
  let Q : System B J :=
    ⟨J.r,J.incl,grounded B _,grounded B _,real_invisible hμ hcf h hs hk hf hL hr hn d A⟩
  obtain ⟨m⟩ := Q.marker
  have hm := m.Lbase
  rw [← hB] at hm
  exact ⟨Q,rfl,rfl,m,sub_eq_zero.mp hm.order_eq_zero⟩

end UniqueCFT.Report.Null
end
