module

public import StressTensor.Cone.Turn
public import StressTensor.Cone.Positive
public import UniqueCFT.Conformal.Radial.MirrorAction
public import UniqueCFT.Analysis.Signed.Convergence

/-! Nonnegative bounded multipliers of the test cone. We only require
observation in probability on one realization. A dilation need not
preserve the lattice itself. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter MeasureTheory UniqueCFT UniqueCFT.Radial UniqueCFT.Transfer
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

/-- Finite compositions of changes used in pushing exterior tests away
from the smaller sphere and averaging the two remaining symmetries. -/
inductive Change (Δ : ℝ) : (TemperedField → TemperedField) → Prop
  | unit : Change Δ id
  | scale (t : ℝ) : Change Δ (sample Δ t)
  | turn {v e} (h : Turn v e) : Change Δ (mirror v).sample
  | comp {g h} : Change Δ g → Change Δ h → Change Δ (g ∘ h)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {r : Realization ν p a μ} {Δ : ℝ} {F G : TemperedField → ℝ}
    {g : TemperedField → TemperedField} {x : Ambient μ}

theorem Change.preserving (h : Change Δ g) (r : Realization ν p a μ)
    (hs : IsScaleCovariant μ Δ) : MeasurePreserving g μ.toMeasure μ.toMeasure := by
  induction h with
  | unit => exact MeasurePreserving.id _
  | scale t => exact sample_preserving hs t
  | turn => exact (mirror _).preserving r.limit
  | comp _ _ hi hj => exact hi.comp hj

/-- Stability of observation under all changes relevant for the cone. -/
def Stable (r : Realization ν p a μ) (Δ : ℝ) (F : TemperedField → ℝ) : Prop :=
  ∀ ⦃g⦄, Change Δ g → Observed r (F ∘ g)

theorem Stable.observed (h : Stable r Δ F) : Observed r F := h .unit

theorem Stable.change (h : Stable r Δ F) (hg : Change Δ g) :
    Stable r Δ (F ∘ g) := fun _ hk => h (.comp hg hk)

theorem Stable.mul (h : Stable r Δ F) (h' : Stable r Δ G) :
    Stable r Δ (fun ω => F ω * G ω) := fun _ hg => (h hg).mul (h' hg)

theorem Stable.map (h : Stable r Δ F) {u : ℝ → ℝ} (hu : Continuous u) :
    Stable r Δ (fun ω => u (F ω)) := fun _ hg => (h hg).map hu

structure Mask (r : Realization ν p a μ) (Δ : ℝ) (F : TemperedField → ℝ) : Prop where
  measurable : AEStronglyMeasurable F μ.toMeasure
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ ω ∂μ.toMeasure, F ω ∈ Set.Icc 0 B
  stable : Stable r Δ F

theorem Mask.one (r : Realization ν p a μ) (Δ : ℝ) : Mask r Δ (fun _ => 1) :=
  ⟨aestronglyMeasurable_const,⟨1,zero_le_one,.of_forall fun _ => ⟨zero_le_one,le_rfl⟩⟩,
    fun _ _ => .const r 1⟩

theorem Mask.mul (h : Mask r Δ F) (h' : Mask r Δ G) :
    Mask r Δ (fun ω => F ω * G ω) := by
  obtain ⟨B,hB,hb⟩ := h.bounded
  obtain ⟨C,hC,hc⟩ := h'.bounded
  refine ⟨h.measurable.mul h'.measurable,⟨B*C,mul_nonneg hB hC,?_⟩,h.stable.mul h'.stable⟩
  filter_upwards [hb,hc] with ω hu hv
  exact ⟨mul_nonneg hu.1 hv.1,mul_le_mul hu.2 hv.2 hv.1 hB⟩

theorem Mask.change (h : Mask r Δ F) (hs : IsScaleCovariant μ Δ)
    (hg : Change Δ g) : Mask r Δ (F ∘ g) := by
  have hp := (hg.preserving r hs).quasiMeasurePreserving
  obtain ⟨B,hB,hb⟩ := h.bounded
  exact ⟨h.measurable.comp_quasiMeasurePreserving hp,⟨B,hB,hp.ae hb⟩,h.stable.change hg⟩

theorem Mask.product (h : Mask r Δ F) (x : Ambient μ) :
    MemLp (fun ω => x ω * F ω) 2 μ.toMeasure := by
  obtain ⟨B,_,hb⟩ := h.bounded
  refine (Lp.memLp x).of_le_mul ((Lp.aestronglyMeasurable x).mul h.measurable) (c := B) ?_
  filter_upwards [hb] with ω hω
  rw [norm_mul,mul_comm,Real.norm_eq_abs (F ω),abs_of_nonneg hω.1]
  exact mul_le_mul_of_nonneg_right hω.2 (norm_nonneg _)

/-- An exterior test before imposing the support restriction. -/
def Weighted (r : Realization ν p a μ) (Δ : ℝ) (x : Ambient μ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → Fin 4) (f : Fin m → RealTest) (F : TemperedField → ℝ),
    (∀ i, Probe (f i)) ∧ Mask r Δ F ∧ x =ᵐ[μ.toMeasure] (fun ω => word c f ω * F ω)

theorem Weighted.test (r : Realization ν p a μ) (Δ : ℝ)
    {m : ℕ} {c : Fin m → Fin 4} {f : Fin m → RealTest}
    (hf : ∀ i, Probe (f i)) (hx : x =ᵐ[μ.toMeasure] word c f) : Weighted r Δ x :=
  ⟨m,c,f,_,hf,Mask.one r Δ,hx.trans (.of_forall fun _ => (mul_one _).symm)⟩

theorem Weighted.mul (hx : Weighted r Δ x) (hg : Mask r Δ G)
    {z : Ambient μ} (hz : z =ᵐ[μ.toMeasure] (fun ω => x ω * G ω)) : Weighted r Δ z := by
  obtain ⟨m,c,f,F,hf,hF,he⟩ := hx
  refine ⟨m,c,f,_,hf,hF.mul hg,hz.trans ?_⟩
  filter_upwards [he] with ω hω
  rw [hω,mul_assoc]

theorem Weighted.positive (hx : Weighted r Δ x) {y : Ambient μ}
    {m : ℕ} {c : Fin m → Fin 4} {f : Fin m → RealTest}
    (hf : ∀ i, Probe (f i)) (hy : y =ᵐ[μ.toMeasure] word c f) : 0 ≤ ⟪y,x⟫ := by
  obtain ⟨n,d,u,F,hu,hF,he⟩ := hx
  obtain ⟨M,hM,hb⟩ := hF.bounded
  rw [← Signed.integral_product]
  refine (hF.stable.observed.positive hF.measurable hM hb (Fin.append c d)
    (append_probe hf hu)).trans_eq (integral_congr_ae ?_)
  filter_upwards [he,hy] with ω hu' hv'
  rw [hu',hv',word_append,mul_assoc]

theorem Weighted.change (hx : Weighted r Δ x) (hs : IsScaleCovariant μ Δ)
    (hg : Change Δ g) {z : Ambient μ} (hz : z =ᵐ[μ.toMeasure] x ∘ g) : Weighted r Δ z := by
  obtain ⟨n,c,f,F,hf,hF,he⟩ := hx
  have hh : ∃ (d : Fin n → Fin 4) (u : Fin n → RealTest), (∀ i, Probe (u i)) ∧
      ∀ ω, word d u ω = word c f (g ω) := by
    clear hz he
    induction hg generalizing c f with
    | unit => exact ⟨_,_,hf,fun _ => rfl⟩
    | scale t => exact ⟨_,_,fun i => (hf i).dilate Δ t,word_dilate Δ t c f⟩
    | turn h => exact ⟨_,_,fun i => h.probe (hf i),h.word c f⟩
    | comp _ _ hi hj =>
      obtain ⟨d,u,hu,hd⟩ := hi c f hf
      obtain ⟨e,v,hv,he⟩ := hj d u hu
      exact ⟨e,v,hv,fun ω => (he ω).trans (hd _)⟩
  obtain ⟨d,u,hu,hd⟩ := hh
  refine ⟨n,d,u,_,hu,hF.change hs hg,hz.trans ?_⟩
  exact ((hg.preserving r hs).quasiMeasurePreserving.ae_eq_comp he).trans
    (.of_forall fun ω => congrArg (· * F (g ω)) (hd ω).symm)

end StressTensor.Cone
end
