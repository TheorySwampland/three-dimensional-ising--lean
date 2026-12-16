module

public import UniqueCFT.Lattice.Report.Gauge.Trial
public import UniqueCFT.Lattice.Report.ReverseFixed
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The finite even-bit trial with an exterior fine letter is the
limit of genuine spin expectations. At fixed spins the unread center
uses a disjoint set of private coins from the other coarse letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open Filter MeasureTheory QFTModel.Ising3D
open Instrument (likelihood likelihood_integral_pos conditioned_mean blockLaw)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius_eq_zero)
open scoped Classical Topology

section

variable {A : Type} [Fintype A] {c : Site → Site} {T : Update c A A}
  {K G : Site → Instrument A} {J O : Finset Site} {k : Site}

private theorem coin_read {I O A : Type} [Fintype A] [Fintype I] [DecidableEq I]
    {c : I → O} (B : BlockRule c A A) (K : I → Instrument A) {k : O}
    (P : Finset O) (hk : k ∉ P) (x : O → A) (f : A → ℝ) (σ : SpinConfiguration) :
    ((Instrument.array K).kernel σ).mean
      (fun z => B.probability P x z * (B.law k z).mean f) =
      ((Instrument.array K).kernel σ).mean (B.probability P x) *
        ((B.output K k).kernel σ).mean f := by
  have hh : Reads (BlockRule.block c k) (fun z => (B.law k z).mean f) := by
    intro z w hw
    exact congrArg (fun m : Law A => m.mean f) (B.respects k z w
      fun i hi => hw i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
  have hd : Disjoint (Finset.univ.filter fun i => c i ∈ P) (BlockRule.block c k) := by
    refine Finset.disjoint_left.mpr fun i hi hj => hk ?_
    exact (Finset.mem_filter.mp hj).2 ▸ (Finset.mem_filter.mp hi).2
  refine (Law.array_disjoint (B.reads_probability P x) hh hd
    (fun i => (K i).kernel σ)).trans ?_
  exact congrArg (_ * ·) (((Instrument.array K).kernel σ).bind_mean (B.law k) f).symm

set_option maxHeartbeats 450000 in
private theorem output_read {I : Type} [d : DecidableEq I] {c : I → Site}
    {T : Update c A A} {K : I → Instrument A} {J : Finset I}
    (h : T.Realizes K G) (a : A) (ho : T.inputs O ⊆ J)
    (hc : T.active k ⊆ J) (hk : k ∉ O) (x : Site → A) (f : A → ℝ)
    (σ : SpinConfiguration) :
    ((Instrument.array fun i : ↥J => K i.val).kernel σ).mean
      (fun z => (T.compile J a).probability O x z * ((T.compile J a).law k z).mean f) =
      likelihood G O x σ * ((G k).kernel σ).mean f := by
  have hd : d = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst d
  let _ : MeasurableSpace A := ⊤
  rw [coin_read (T.compile J a) (fun i => K i.val) O hk x f σ,
    h.probability_at a ho x σ, h a k σ]
  exact congrArg (fun m : Law A => likelihood G O x σ * m.mean f)
    (T.compile_kernel K a a J hc σ)

set_option maxHeartbeats 500000 in
theorem fixed_tag (ν : CriticalState) (h : T.Realizes K G) (a : A) (ho : T.inputs O ⊆ J)
    (hc : T.active k ⊆ J) (hk : k ∉ O) (x : Site → A) (f : A → ℝ)
    (E : Finset Site) (y : Site → A) :
    ((blockLaw K ν.val J E y).observed (T.compile J a).law O x).mean
      (fun z => ((T.compile J a).law k z).mean f) =
      weightedMean ν (fun σ => likelihood K E y σ * likelihood G O x σ)
        (fun σ => ((G k).kernel σ).mean f) := by
  unfold Law.observed weightedMean
  rw [Law.tilt_mean,blockLaw,conditioned_mean,conditioned_mean,
    div_div_div_cancel_right₀ (likelihood_integral_pos K ν.val E y).ne']
  apply congrArg₂ (· / ·)
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [mul_assoc]
    exact congrArg (likelihood K E y σ * ·) (output_read h a ho hc hk x f σ)
  · exact integral_congr_ae (.of_forall fun σ =>
      congrArg (likelihood K E y σ * ·) (h.probability_at a ho x σ))

end

open Radial
open Radial.Step (input)

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {f : RealTest}
    {n s : ℕ} (M : Restart.EvenMarker P f) (w : Weight) (i : P.menu.I) (a : P.menu.A)
    (hn : 0 < n) (j : ℕ) {W : Allowed P s} {Y : Allowed P (s*n)} {t : ℝ}

theorem trial_limit (h : W.Follows Y hn t) (hi : Y.slot = i) :
    Tendsto (fun k => weightedMean ν
      (fun σ => likelihood W.copies ((Outside.cube (input n j)).cells k) (fun _ => a) σ *
        likelihood Y.copies ((box j).erase 0) (fun _ => a) σ)
      (fun σ => ((Y.copies 0).kernel σ).mean (fun b => if M.tag b then 1 else 0)))
      atTop (𝓝 (trial M w i a hn j (W.radial w a) t)) := by
  let J := input n j
  let O := (box j).erase 0
  let T := (P.menu.rule i).update hn t P.menu.mark
  let x := fun _ : Site => a
  let H := fun b => if M.tag b then (1:ℝ) else 0
  have hr : T.Realizes W.copies Y.copies := by unfold T; rw [← hi]; exact h
  have ht : T.inputs (box j) ⊆ J := Update.cell_inputs_subset _ hn t _ j
  have hz : (0:Site) ∈ box j :=
    mem_box_iff_latticeRadius_le.mpr ((latticeRadius_eq_zero.mpr rfl).le.trans (Nat.zero_le _))
  have ho := (T.inputs_mono (Finset.erase_subset 0 (box j))).trans ht
  have hc := (T.subset_inputs hz).trans ht
  have he := W.limit.observed (Outside.cube J) x (fun _ => a) (T.compile J a).law O x
    (fun z => ((T.compile J a).law 0 z).mean H)
  unfold trial
  rw [W.finite_radial]
  exact he.congr (fun k => fixed_tag ν hr a ho hc (Finset.notMem_erase _ _) x H
    ((Outside.cube J).cells k) x)

end UniqueCFT.Report.Gauge
end
