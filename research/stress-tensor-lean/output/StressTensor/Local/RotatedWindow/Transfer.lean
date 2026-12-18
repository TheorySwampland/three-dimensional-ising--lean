module

public import StressTensor.Native.Cut.Stage
public import StressTensor.Bump.Main
public import StressTensor.Local.Embedding.Cut
import StressTensor.Shear.Fusion.Probe
import Mathlib.Tactic.FieldSimp

/-! Transfer to an integrated equality from limits at mirrored moving centers. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.RotatedWindow

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Native.Cut
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ}

variable {d : Stage} {u : Point 2} {P Q : ℕ → Site → ℝ}

/-- Centers are paired in the continuum. No rotation of the discrete lattice is used. -/
def Matched (d : Stage) (u : Point 2) (P Q : ℕ → Site → ℝ) : Prop :=
  ∀ y ∈ tsupport ⇑(Bump.φ 1), ∀ (τ : ℕ → ℕ), Tendsto τ atTop atTop →
    ∀ x x' : ℕ → Site, Tendsto (fun n => latticePoint (d.mesh (τ n)) (x n)) atTop (𝓝 y) →
    Tendsto (fun n => latticePoint (d.mesh (τ n)) (x' n)) atTop (𝓝 ((mirror u).motion y)) →
    ∃ l : ℝ, Tendsto (fun n => P (τ n) (x n)) atTop (𝓝 l) ∧
      Tendsto (fun n => Q (τ n) (x' n)) atTop (𝓝 l)

def weighted (d : Stage) (P : ℕ → Site → ℝ) (n : ℕ) (i : Site) : ℝ :=
  Bump.φ 1 (latticePoint (d.mesh n) i) * P n i

theorem Matched.weighted_limit (h : Matched d u P Q)
    (y : Point 2) (τ : ℕ → ℕ) (ht : Tendsto τ atTop atTop)
    (x x' : ℕ → Site) (hx : Tendsto (fun n => latticePoint (d.mesh (τ n)) (x n)) atTop (𝓝 y))
    (hx' : Tendsto (fun n => latticePoint (d.mesh (τ n)) (x' n)) atTop (𝓝 ((mirror u).motion y))) :
    ∃ l : ℝ, Tendsto (fun n => weighted d P (τ n) (x n)) atTop (𝓝 l) ∧
      Tendsto (fun n => weighted d Q (τ n) (x' n)) atTop (𝓝 l) := by
  by_cases hy : y ∈ tsupport ⇑(Bump.φ 1)
  · obtain ⟨l,hl,hq⟩ := h y hy τ ht x x' hx hx'
    refine ⟨_, (((Bump.φ 1).continuous.tendsto y).comp hx).mul hl, ?_⟩
    simpa only [weighted, Function.comp_apply, Bump.radial 1 (mirror_radius u y)]
      using ((((Bump.φ 1).continuous.tendsto _).comp hx').mul hq)
  have hv := (isClosed_tsupport ⇑(Bump.φ 1)).isOpen_compl.mem_nhds hy
  have he := ((mirror u).motion.continuous.tendsto _).comp hx'
  rw [mirror_twice] at he
  refine ⟨0, tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [hx.eventually hv] with n hn
    exact (mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hn) _).symm
  filter_upwards [he.eventually hv] with n hn
  rw [weighted, ← Bump.radial 1 (mirror_radius u _)]
  exact (mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hn) _).symm

theorem Matched.along (h : Matched d u P Q) :
    ∃ G, Lower.Window.Along d.mesh (weighted d P) G ∧
      Lower.Window.Along d.mesh (weighted d Q) (G ∘ (mirror u).motion) := by
  let r := fun (y : Point 2) (n : ℕ) => roundSite (d.mesh n) y
  have hr (y : Point 2) : Tendsto (fun n => latticePoint (d.mesh n) (r y n)) atTop (𝓝 y) :=
    (((Agreement.locate_tendsto (y, (0 : Config 2 0))).comp
      (tendsto_inv_atTop_nhdsGT_zero.comp d.grow)).fst_nhds)
  choose G hG using fun y => h.weighted_limit y id tendsto_id _ _ (hr y) (hr _)
  refine ⟨G, ?_, ?_⟩
  · intro τ ht y x hx
    obtain ⟨l,hl,hq⟩ := h.weighted_limit y τ ht x (r ((mirror u).motion y) ∘ τ)
      hx ((hr _).comp ht)
    exact tendsto_nhds_unique hq ((hG y).2.comp ht) ▸ hl
  intro τ ht y x hx
  have he : Tendsto (fun n => latticePoint (d.mesh (τ n)) (x n)) atTop
      (𝓝 ((mirror u).motion ((mirror u).motion y))) := by rwa [mirror_twice]
  obtain ⟨l,hp,hl⟩ := h.weighted_limit ((mirror u).motion y) τ ht (r _ ∘ τ) x
    ((hr _).comp ht) he
  rw [Function.comp_apply, ← tendsto_nhds_unique hp ((hG _).1.comp ht)]
  exact hl

def window (d : Stage) (P : ℕ → Site → ℝ) (n : ℕ) : ℝ :=
  (d.s n : ℝ)^(-3:ℝ) * ∑ i ∈ Affine.innerBox (d.R n), weighted d P n i

theorem window_limit {G : Point 2 → ℝ} (h : Lower.Window.Along d.mesh (weighted d P) G) :
    Tendsto (window d P) atTop (𝓝 ((d.δ⁻¹)^3 * ∫ y, G y)) := by
  have he (n : ℕ) (i : Site) (hi : i ∉ Affine.innerBox (d.R n)) : weighted d P n i = 0 := by
    have hz := not_ne_iff.mp (mt (Affine.support_inner (d.pos n) Bump.phi_inner) hi)
    exact mul_eq_zero_of_left hz _
  have hi := h.integral d.vanishes (Bump.compact 1).isCompact
    (fun _ _ hx => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _)
    (fun n => ⟨_, he n⟩)
  refine (((d.ratio.inv₀ d.positive.ne').pow 3).mul hi).congr' ?_
  filter_upwards [d.wide.eventually (eventually_gt_atTop 0)] with n hn
  rw [tsum_eq_sum (s := Affine.innerBox (d.R n)) (fun i hi => by rw [he n i hi, mul_zero]),
    ← Finset.mul_sum, ← mul_assoc, window, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat]
  congr 1
  have hs : (0:ℝ) < d.s n := Nat.cast_pos.mpr hn
  have hr := d.pos n
  rw [Stage.mesh]
  field_simp

theorem Matched.transfer (h : Matched d u P Q) :
    Tendsto (fun n => window d P n - window d Q n) atTop (𝓝 0) := by
  obtain ⟨G,hp,hq⟩ := h.along
  have he : (∫ y, (G ∘ (mirror u).motion) y) = ∫ y, G y :=
    (Shear.Fusion.rigid_volume (mirror u)).integral_comp
      (mirror u).motion.toMeasurableEquiv.measurableEmbedding G
  have hl := (window_limit hp).sub (window_limit hq)
  rw [he, sub_self] at hl
  exact hl

end StressTensor.Local.RotatedWindow
end
