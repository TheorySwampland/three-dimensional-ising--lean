module

public import UniqueCFT.Lattice.Report.ReverseExpectation
public import UniqueCFT.Lattice.Report.BlockMean

/-! A finite coarse observation has a forward mean on just the
active fine inputs. The same mean pairs with the finite reverse
operator whenever all observed letters have been included. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory
open scoped Classical

variable {A : Type} [Fintype A] {c : Site → Site} (T : Update c A A)
    {O D : Finset Site}

def forward (O : Finset Site) (u : (↥O → A) → ℝ) (x : Site → A) : ℝ :=
  (Law.array fun j : ↥O => T.rule j.val x).mean u

theorem forward_reads (O : Finset Site) (u : (↥O → A) → ℝ) :
    Reads (T.inputs O) (forward T O u) := by
  intro x y he
  have h : (fun j : ↥O => T.rule j.val x) = (fun j : ↥O => T.rule j.val y) :=
    funext fun j => T.local_rule j.val x y fun i hi => he i (T.subset_inputs j.property hi)
  rw [forward,forward,h]

theorem forward_project (hO : O ⊆ D) (u : (↥O → A) → ℝ)
    (a : A) (J : Finset Site) (x : ↥J → A) :
    (((T.compile J a).report D) x).mean (Instrument.restrictReading hO u) =
      forward T O u (Update.fill J a x) := by
  let K : Site → Instrument A := fun i =>
    ⟨∅,fun _ => T.rule i (Update.fill J a x),fun _ _ _ _ => rfl⟩
  exact Instrument.projection_average K hO u (fun _ => false)

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {W : Allowed P s} {V : Allowed P (s*n)} {hn : 0 < n}
    {t : ℝ} [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]

theorem finite_pair (h : W.Follows V hn t) (a : P.menu.A)
    (hO : O ⊆ D) (u : (↥O → P.menu.A) → ℝ) (f : (Site → P.menu.A) → ℝ) :
    let T := (P.menu.rule V.slot).update hn t P.menu.mark
    let J := T.inputs D
    (∫ y, u (O.restrict y) * W.back hn t V.slot a D y f ∂Instrument.table V.copies ν.val) =
      ∫ x, forward T O u x * f (Update.fill J a (J.restrict x)) ∂Instrument.table W.copies ν.val := by
  intro T J
  have he (x : Site → P.menu.A) :
      forward T O u x = forward T O u (Update.fill J a (J.restrict x)) := by
    refine forward_reads T O u _ _ fun i hi => ?_
    have hj : i ∈ J := T.inputs_mono hO hi
    simp [Update.fill,hj]
  refine (h.back_pair a D f (Instrument.restrictReading hO u)).trans ?_
  simp_rw [forward_project]
  refine (W.average J (fun z => f (Update.fill J a z) *
    forward T O u (Update.fill J a z))).symm.trans ?_
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by dsimp only; rw [he x,mul_comm]

end UniqueCFT.Report.Null
end
