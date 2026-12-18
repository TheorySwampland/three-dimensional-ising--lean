module

public import StressTensor.Lower.Window.Grid
public import StressTensor.Local.Embedding.Scale
import Mathlib.Tactic.Linarith

/-! A sequential microscopic limit at each moving center suffices for
the full physical window. Interleaving identifies the sequence-dependent
limits before applying the one-site Riemann theorem. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Embedding

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Topology

private def weave {α : Type*} (u v : ℕ → α) (n : ℕ) :=
  if n%2 = 0 then u (n/2) else v (n/2)

private theorem tendsto_weave {α : Type*} {u v : ℕ → α} {l : Filter α}
    (hu : Tendsto u atTop l) (hv : Tendsto v atTop l) :
    Tendsto (weave u v) atTop l := by
  refine tendsto_def.mpr fun E he => ?_
  have hd : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  filter_upwards [hd.eventually (hu.eventually he),hd.eventually (hv.eventually he)] with n h₁ h₂
  rw [Set.mem_preimage]
  unfold weave
  split <;> assumption

variable {F : ℝ → ℕ → Site → ℝ} {ρ : RealTest} {y : Point 2} {δ : ℝ}

def AtPoint (F : ℝ → ℕ → Site → ℝ) (δ : ℝ) (y : Point 2) : Prop :=
  ∀ (R : ℕ → ℝ) (s : ℕ → ℕ) (x : ℕ → Site), Tendsto R atTop atTop →
    Tendsto s atTop atTop → Tendsto (fun n => (s n:ℝ) / R n) atTop (𝓝 δ) →
    Tendsto (fun n => latticePoint (R n)⁻¹ (x n)) atTop (𝓝 y) →
    ∃ l : ℝ, Tendsto (fun n => F (R n) (s n) (x n)) atTop (𝓝 l)

theorem AtPoint.common (h : AtPoint F δ y) (hδ : 0 < δ) :
    ∃ l : ℝ, ∀ (R : ℕ → ℝ) (s : ℕ → ℕ) (x : ℕ → Site), Tendsto R atTop atTop →
    Tendsto s atTop atTop → Tendsto (fun n => (s n:ℝ) / R n) atTop (𝓝 δ) →
      Tendsto (fun n => latticePoint (R n)⁻¹ (x n)) atTop (𝓝 y) →
      Tendsto (fun n => F (R n) (s n) (x n)) atTop (𝓝 l) := by
  let S : ℕ → ℝ := Nat.cast
  have hS : Tendsto S atTop atTop := tendsto_natCast_atTop_atTop
  let z := fun n => roundSite (S n)⁻¹ y
  have hz : Tendsto (fun n => latticePoint (S n)⁻¹ (z n)) atTop (𝓝 y) :=
    (((Agreement.locate_tendsto (y, (0 : Config 2 0))).comp
      (tendsto_inv_atTop_nhdsGT_zero.comp hS)).fst_nhds)
  let q := Contact.coarseSide δ ∘ S
  have hq := (Contact.coarse_width_tendsto hδ).comp hS
  have hr := (coarse_ratio hδ).comp hS
  obtain ⟨l,hl⟩ := h S q z hS hq hr hz
  refine ⟨l,fun R s x hR hs ht hx => ?_⟩
  have hm : Tendsto (fun n => latticePoint (weave S R n)⁻¹ (weave z x n)) atTop (𝓝 y) := by
    refine (tendsto_weave hz hx).congr fun n => ?_
    unfold weave
    split <;> rfl
  have hm' : Tendsto (fun n => (weave (α := ℕ) q s n : ℝ) / weave S R n) atTop (𝓝 δ) := by
    refine (tendsto_weave hr ht).congr fun n => ?_
    unfold weave
    split <;> rfl
  obtain ⟨b,hb⟩ := h _ _ _ (tendsto_weave hS hR) (tendsto_weave hq hs) hm' hm
  have h₂ : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun _ => by simp only [id_eq]; omega) tendsto_id
  have h₃ : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => by simp only [id_eq]; omega) tendsto_id
  have he : l = b := by
    refine tendsto_nhds_unique_of_eventuallyEq hl (hb.comp h₂) (.of_forall fun n => ?_)
    simp only [Function.comp_apply, q, weave, show (2*n)%2 = 0 by omega, ite_true,
      show (2*n)/2 = n by omega]
  rw [he]
  exact (hb.comp h₃).congr fun n => by
    simp only [Function.comp_apply, weave, show (2*n+1)%2 ≠ 0 by omega, ite_false,
      show (2*n+1)/2 = n by omega]

theorem window_site {R : ℝ} (hR : 0 < R) (hi : tsupport ⇑ρ ⊆ {x | ‖x‖ < 1})
    {x : Site} (hx : x ∉ box ⌊R⌋₊) : ρ (latticePoint R⁻¹ x) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hu
  have h : ‖latticePoint R⁻¹ x‖ < 1 := hi hu
  rw [Unit.norm_location hR,div_lt_iff₀ hR,one_mul] at h
  exact hx (mem_box_iff_latticeRadius_le.mpr (Nat.le_floor h.le))

theorem riemann (hc : HasCompactSupport ⇑ρ) (hi : tsupport ⇑ρ ⊆ {x | ‖x‖ < 1})
    (hδ : 0 < δ) (h : ∀ y ∈ tsupport ⇑ρ, AtPoint F δ y) :
    ∃ l : ℝ, ∀ (R : ℕ → ℝ) (s : ℕ → ℕ), Tendsto R atTop atTop →
      Tendsto s atTop atTop → Tendsto (fun n => (s n:ℝ) / R n) atTop (𝓝 δ) →
      Tendsto (fun n => ((R n)⁻¹)^3 *
        ∑ x ∈ box ⌊R n⌋₊, ρ (latticePoint (R n)⁻¹ x) * F (R n) (s n) x) atTop (𝓝 l) := by
  let U := fun R s x => ρ (latticePoint R⁻¹ x) * F R s x
  have hu (y : Point 2) : AtPoint U δ y := by
    intro R s x hR hs ht hx
    by_cases hy : y ∈ tsupport ⇑ρ
    · obtain ⟨l,hl⟩ := h y hy R s x hR hs ht hx
      exact ⟨_, ((ρ.continuous.tendsto y).comp hx).mul hl⟩
    refine ⟨0,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hx.eventually ((isClosed_tsupport ⇑ρ).isOpen_compl.mem_nhds hy)] with n hn
    exact (mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hn) _).symm
  choose G hG using fun y => (hu y).common hδ
  refine ⟨∫ y, G y,fun R s hR hS hr => ?_⟩
  let S := fun n => max 1 (R n)
  have hs : Tendsto S atTop atTop := tendsto_atTop_mono (fun _ => le_max_right _ _) hR
  have hp (n : ℕ) : 0 < S n := lt_max_of_lt_left one_pos
  have ha : IsVanishingMesh (fun n => (S n)⁻¹) :=
    ⟨fun n => inv_pos.mpr (hp n), tendsto_inv_atTop_zero.comp hs⟩
  have hr' : Tendsto (fun n => (s n:ℝ) / S n) atTop (𝓝 δ) := by
    refine hr.congr' ?_
    filter_upwards [hR.eventually (eventually_ge_atTop 1)] with n hn
    simp only [S, max_eq_right hn]
  have ht : Lower.Window.Along (fun n => (S n)⁻¹) (fun n => U (S n) (s n)) G :=
    fun φ hφ y x hx => hG y (S ∘ φ) (s ∘ φ) x (hs.comp hφ) (hS.comp hφ) (hr'.comp hφ) hx
  have hz (n : ℕ) (x : Site) (hx : x ∉ box ⌊S n⌋₊) : U (S n) (s n) x = 0 :=
    mul_eq_zero_of_left (window_site (hp n) hi hx) _
  refine (ht.integral ha hc.isCompact (fun _ _ hy =>
    mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _)
    (fun n => ⟨_,hz n⟩)).congr' ?_
  filter_upwards [hR.eventually (eventually_ge_atTop 1)] with n hn
  rw [tsum_eq_sum (s := box ⌊S n⌋₊) (fun x hx => by rw [hz n x hx, mul_zero]),
    ← Finset.mul_sum]
  simp only [S,max_eq_right hn,U]

end StressTensor.Local.Embedding
end
