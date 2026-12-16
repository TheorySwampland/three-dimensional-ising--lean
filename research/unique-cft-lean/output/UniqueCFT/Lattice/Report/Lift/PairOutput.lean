module

public import UniqueCFT.Lattice.Report.Lift.PairInput

/-! Summing out the unobserved coarse letters in a finite update.
The test may inspect any subset of the output cells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Radial
open scoped Classical

variable {A : Type} [Fintype A] {O E : Finset Site}

theorem array_indicator (p : Site → Law A) (a : A) (ho : O ⊆ E) (x : Site → A) :
    (Law.array (fun i : ↥E => p i.val)).mean
      (fun y => indicator O x (Update.fill E a y)) = ∏ j ∈ O, (p j).mass (x j) := by
  let q := fun j : Site => fun b : A => if j ∈ O then if b = x j then (1:ℝ) else 0 else 1
  have he (y : ↥E → A) :
      indicator O x (Update.fill E a y) = ∏ j : ↥E, q j.val (y j) := by
    by_cases h : ∀ j ∈ O, Update.fill E a y j = x j
    · rw [indicator,ite_eq_left h]
      symm
      refine Finset.prod_eq_one fun j _ => ?_
      by_cases hj : j.val ∈ O
      · have hy : y j = x j.val := by simpa [Update.fill,j.property] using h j.val hj
        simp [q,hj,hy]
      simp [q,hj]
    rw [indicator,ite_eq_right h]
    push Not at h
    obtain ⟨j,hj,hy⟩ := h
    have hn : y ⟨j,ho hj⟩ ≠ x j := by simpa [Update.fill,ho hj] using hy
    exact (Finset.prod_eq_zero (Finset.mem_univ (⟨j,ho hj⟩ : ↥E)) (by simp [q,hj,hn])).symm
  let m := fun j : Site => ∑ b, (p j).mass b * q j b
  calc
    _ = ∏ j : ↥E, m j.val := by
      unfold Law.mean m
      rw [Fintype.prod_sum (fun (j : ↥E) b => (p j.val).mass b * q j.val b)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [he,Finset.prod_mul_distrib,Law.array]
    _ = ∏ j ∈ E, m j := Finset.prod_coe_sort E m
    _ = ∏ j ∈ O, m j := (Finset.prod_subset ho fun j _ hj => by simp [m,q,hj,Law.total]).symm
    _ = _ := Finset.prod_congr rfl fun j hj => by simp [m,q,hj]

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {W : Allowed P s} {V : Allowed P (s*n)}

theorem output_pair (hy : D.Realized W V) (ho : O ⊆ E) (x : Site → P.menu.A)
    (f : (Site → P.menu.A) → ℝ) :
    ((V.array E).law ν.val).mean (fun y =>
      W.back D.positive (D.gain (W.radial w a)) D.slot a E (Update.fill E a y) f *
        indicator O x (Update.fill E a y)) =
      ((W.array (cells n E)).law ν.val).mean (fun z =>
        factor D (W.radial w a) O x (Update.fill _ a z) * f (Update.fill _ a z)) := by
  let T := (P.menu.rule V.slot).update D.positive (D.gain (W.radial w a)) P.menu.mark
  let J := T.inputs E
  let q := (W.array J).law ν.val
  let R := (T.compile J a).report E
  let u := fun z => f (Update.fill J a z)
  let g := fun y => indicator O x (Update.fill E a y)
  have hJ : J = cells n E := by
    ext i
    simp only [J,T,Update.inputs,Finset.mem_biUnion,cells,Formula.update]
  have hb (y : ↥E → P.menu.A) :
      W.back D.positive (D.gain (W.radial w a)) D.slot a E (Update.fill E a y) f =
        (q.posterior R y).mean u := by
    rw [←hy.2]
    have he : E.restrict (Update.fill E a y) = y := funext fun i => by simp [Update.fill,i.property]
    have ht := (T.compile J a).report_posterior q E (Update.fill E a y)
    rw [he] at ht
    unfold R
    rw [ht]
    rfl
  have hd : (V.array E).law ν.val = q.bind R := hy.1.law_report a E
  rw [hd,←hJ]
  refine Eq.trans (congrArg (q.bind R).mean
    (show (fun y => W.back D.positive (D.gain (W.radial w a)) D.slot a E (Update.fill E a y) f *
        indicator O x (Update.fill E a y)) = fun y => g y * (q.posterior R y).mean u from
      funext fun y => by rw [hb,mul_comm])) ?_
  rw [q.disintegrate]
  refine congrArg q.mean (funext fun z => ?_)
  have he : (R z).mean g = ∏ j ∈ O, ((T.compile J a).law j z).mass (x j) :=
    array_indicator (fun i => (T.compile J a).law i z) a ho x
  rw [he,mul_comm,factor,Step.rule,←hy.2]
  rfl

end UniqueCFT.Report.Lift
end
