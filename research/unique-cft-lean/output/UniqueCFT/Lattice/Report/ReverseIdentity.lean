module

public import UniqueCFT.Lattice.Report.ReverseProject

/-! At fixed spins an exterior report cannot change a posterior test
confined to the other cells. Averaging the local posterior against the
conditioned spins then gives the exact finite reverse kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D MeasureTheory
open scoped Classical

namespace BlockRule

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]
    {c : I → Site} (T : BlockRule c A B) (q : I → Law A)
    {D O : Finset Site} (y : Site → B) {f : (I → A) → ℝ}

set_option maxHeartbeats 500000 in
theorem mean_reverse (hd : D ⊆ O)
    (hf : Reads (Finset.univ.filter fun i => c i ∈ D) f) :
    let p := Law.array q
    p.mean (fun x => T.probability O y x * f x) =
      p.mean (T.probability O y) * (p.observed T.law D y).mean f := by
  intro p
  have hsplit (x) : T.probability O y x = T.probability (O \ D) y x * T.probability D y x :=
    (Finset.prod_sdiff hd).symm
  have hdis : Disjoint (Finset.univ.filter fun i => c i ∈ O \ D)
      (Finset.univ.filter fun i => c i ∈ D) :=
    Finset.disjoint_left.mpr fun _ hi hj =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).2).2 (Finset.mem_filter.mp hj).2
  have hpr (u : Finset Site) : Reads (Finset.univ.filter fun i => c i ∈ u)
      (T.probability u y) := by
    intro x z h
    refine Finset.prod_congr rfl fun j hj => congrArg (fun p : Law B => p.mass (y j))
      (T.respects j x z ?_)
    exact fun i hi => h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm ▸ hj⟩)
  have hr : Reads (Finset.univ.filter fun i => c i ∈ D)
      (fun x => T.probability D y x * f x) := fun x z h =>
    congrArg₂ (· * ·) (hpr D x z h) (hf x z h)
  have he : p.mean (T.probability O y) =
      p.mean (T.probability (O \ D) y) * p.mean (T.probability D y) :=
    (congrArg p.mean (funext hsplit)).trans
      (Law.array_disjoint (hpr _) (hpr _) hdis q)
  have hw : p.mean (T.probability D y) * (p.observed T.law D y).mean f =
      p.mean (fun x => T.probability D y x * f x) :=
    p.tilt_mul_mean (L := T.probability D y)
      (fun x => Finset.prod_pos fun i _ => (T.law i x).positive _) f
  rw [he, mul_assoc, hw]
  simp only [hsplit, mul_assoc]
  exact Law.array_disjoint (hpr _) hr hdis q

end BlockRule

namespace Update

variable {A B : Type} [Fintype A] [Fintype B]
    {c : Site → Site} {T : Update c A B}
    {K : Site → Instrument A} {G : Site → Instrument B}
    {J D S O : Finset Site} {f : (Site → A) → ℝ}

omit [Fintype A] in
theorem compile_reads (a : A) (J : Finset Site) (hc : ∀ i ∈ S, c i ∈ D)
    (hf : Reads S f) :
    Reads (Finset.univ.filter fun i : ↥J => c i.val ∈ D) (fun x => f (fill J a x)) := by
  intro x y h
  apply hf
  intro i hi
  unfold fill
  split
  · exact h _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc i hi⟩)
  · rfl

theorem Realizes.probability_at {I : Type} [e : DecidableEq I] {g : I → Site}
    {U : Update g A B} {L : I → Instrument A} (h : U.Realizes L G) (a : A)
    {F : Finset I} (ho : U.inputs O ⊆ F) (y : Site → B) (σ : SpinConfiguration) :
    ((Instrument.array fun j : ↥F => L j.val).kernel σ).mean
      ((U.compile F a).probability O y) = Instrument.likelihood G O y σ := by
  have he : e = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst e
  let _ : MeasurableSpace A := ⊤
  exact ((U.compile F a).output_probability (fun i => L i.val) O y σ).trans
    (((congrFun (U.likelihood_compile L a a ho y) σ).symm).trans (h.likelihood a y σ O).symm)

set_option maxHeartbeats 500000 in
theorem Realizes.reverse (h : T.Realizes K G) (ν : CriticalState) (a : A)
    (hd : D ⊆ O) (ho : T.inputs O ⊆ J) (hc : ∀ i ∈ S, c i ∈ D)
    (hf : Reads S f) (y : Site → B) :
    let q := (Instrument.array fun i : ↥J => K i.val).law ν.val
    (q.observed (T.compile J a).law O y).mean (fun x => f (fill J a x)) =
      weightedMean ν (Instrument.likelihood G O y) (T.posteriorAt K a J D y f) := by
  intro q
  unfold Law.observed weightedMean
  rw [Law.tilt_mean, h.probability ν.val a y ho, Instrument.law_mean]
  apply congrArg (· / _)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun σ => ?_
  have hr := (T.compile J a).mean_reverse (fun i => (K i.val).kernel σ) y hd
    (compile_reads a J hc hf)
  refine hr.trans (congrArg (· * T.posteriorAt K a J D y f σ) ?_)
  exact h.probability_at a ho y σ

end Update
end UniqueCFT.Report
end
