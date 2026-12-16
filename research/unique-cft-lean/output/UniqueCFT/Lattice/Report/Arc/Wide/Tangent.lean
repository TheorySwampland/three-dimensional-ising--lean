module

public import UniqueCFT.Lattice.Report.Arc.Wide.Taylor
public import UniqueCFT.Lattice.Report.Arc.TaylorScore
public import UniqueCFT.Lattice.Report.Arc.ArbitraryScore
public import UniqueCFT.Lattice.Report.Speed.Derivative

/-! The actual finite-volume log-ratio derivative on a coefficient
arc. The fine energy inserts a copy of the ordered source at each
site. Varying the calibration inserts the score at each output. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null
open Radial (Space Weight Step source)
open scoped TensorProduct Classical

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {n : ℕ}
    {w : Weight} {a : P.menu.A} (B : Base A) (D : Step P n w a)
    (q : A ⊗[ℝ] Space P.menu.A) (h : Space P.menu.A)
    (j : ℕ) (x : Site → P.menu.A)

theorem finsum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : A ⊗[ℝ] E) {ι : Type} (S : Finset ι) (v : ι → E → ℝ)
    (h : ∀ i, AnalyticAt ℝ (v i) (coefficient B.residue.toLinearMap Q)) :
    taylor B Q (fun x => ∑ i ∈ S, v i x) = ∑ i ∈ S, taylor B Q (v i) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,taylor_const,map_zero]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi,taylor_add B Q (h i) (S.analyticAt_fun_sum
      (f := v) (fun i _ => h i)),ih]

theorem analytic_mass (z : Resampling.Word P.menu.A (size n j)) (u : Space P.menu.A) :
    AnalyticAt ℝ (fun v => (D.posterior j x v).mass z) u := by
  let W := fun (z : Resampling.Word P.menu.A (size n j)) u => Real.exp (D.logWeight j x z u)
  have hw (z) : AnalyticAt ℝ (W z) u := (D.logWeight_analytic j x z _).rexp'
  have ht : (∑ v, W v u) ≠ 0 :=
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨z,Finset.mem_univ _⟩).ne'
  exact (hw z).div (Finset.analyticAt_fun_sum _ (fun v _ => hw v)) ht

def reportDerivative (z : Response.Block.Table n P.menu.A) (y : P.menu.A) :=
  taylor B q (fun u => fderiv ℝ (D.logLetter z y) u h)

theorem reportDerivative_zero (z : Response.Block.Table n P.menu.A) :
    ∑ y, (report B D q).value z y * reportDerivative B D q h z y = 0 :=
  taylor_logScore_zero B D q h z

set_option synthInstance.maxHeartbeats 120000 in
theorem analytic_expect (v : (Site → P.menu.A) → Space P.menu.A → ℝ)
    (hv : ∀ y u, AnalyticAt ℝ (v y) u) (u : Space P.menu.A) :
    AnalyticAt ℝ (fun t => D.expect j x t (fun y => v y t)) u := by
  unfold Step.expect Law.mean
  exact Finset.analyticAt_fun_sum _ (fun z _ => (analytic_mass D j x z u).mul (hv _ u))

set_option synthInstance.maxHeartbeats 120000 in
theorem taylor_expect (v : (Site → P.menu.A) → Space P.menu.A → ℝ)
    (hv : ∀ y u, AnalyticAt ℝ (v y) u) :
    taylor B q (fun t => D.expect j x t (fun y => v y t)) =
      expect w a q (report B D q) j x (fun _ => a) (fun y => taylor B q (v y)) := by
  let g := fun z t => (D.posterior j x t).mass z *
    v (Update.fill (Step.input n j) a z) t
  have hg (z) : AnalyticAt ℝ (g z) (coefficient B.residue.toLinearMap q) :=
    (analytic_mass D j x z _).mul (hv _ _)
  change taylor B q (fun t => ∑ z, g z t) = _
  rw [taylor_sum B q g hg,expect]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold g
  rw [taylor_mul B q (analytic_mass D j x z _) (hv _ _),taylor_mass]
  have he : Update.fill (Step.input n j) a z =
      Instrument.overwrite (box (size n j)) (fun _ => a) z := by
    funext i
    simp only [Step.input,size,Update.fill,Instrument.overwrite]
  rw [he]

variable {Y : Type} [Fintype Y] {c : Base A}

def hidden (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading c n Y)
    (j : ℕ) (x e : Site → Y) (V : Local A Y) (k : Site) :=
  expect w a q T j x e (fun y => eval y (shiftA A Y k V))

def visible (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading c n Y)
    (j : ℕ) (x e : Site → Y) (g : Response.Block.Table n Y → Y → A) (k : Site) :=
  expect w a q T j x e (fun y => eval y (scoreCylinder g k (x k)))

theorem taylor_micro (k : Site) :
    taylor B q (fun u => D.micro j x u h k) =
      hidden w a q (report B D q) j x (fun _ => a) (1 ⊗ₜ[ℝ] root w a h) k := by
  let v := fun y (_ : Space P.menu.A) => source w a h k y
  refine (taylor_expect B D q j x v (fun _ _ => analyticAt_const)).trans ?_
  unfold hidden
  refine congrArg (expect _ _ _ _ _ _ _) (funext fun y => ?_)
  rw [shiftA_eval,eval_tmul,root_apply]
  have he : Radial.shift k y = Projection.shift k y := funext fun i => congrArg y (add_comm i k)
  simp only [v,taylor_const,source,he,Algebra.algebraMap_eq_smul_one]

theorem taylor_coarse (k : Site) :
    taylor B q (fun u => D.coarse j x u h k) =
      visible w a q (report B D q) j x (fun _ => a) (reportDerivative B D q h) k := by
  let v := fun y u => D.response x u h k y
  refine (taylor_expect B D q j x v (fun y u => logScore_analytic D h _ _ u)).trans ?_
  unfold visible
  refine congrArg (expect _ _ _ _ _ _ _) (funext fun y => ?_)
  rw [eval_scoreCylinder]
  rfl

theorem analytic_micro (k : Site) (u : Space P.menu.A) :
    AnalyticAt ℝ (fun t => D.micro j x t h k) u :=
  analytic_expect D j x (fun y _ => source w a h k y) (fun _ _ => analyticAt_const) u

theorem analytic_coarse (k : Site) (u : Space P.menu.A) :
    AnalyticAt ℝ (fun t => D.coarse j x t h k) u :=
  analytic_expect D j x (fun y v => D.response x v h k y)
    (fun _ _ => logScore_analytic D h _ _ _) u

def direction (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading c n Y)
    (V : Local A Y) (g : Response.Block.Table n Y → Y → A) (x e : Site → Y) (j : ℕ) :=
  (∑ i ∈ box (size n j), (hidden w a q T j x e V i -
    hidden w a q T j (Function.update x 0 a) e V i)) +
  ∑ k ∈ box j, (visible w a q T j x e g k - visible w a q T j (Function.update x 0 a) e g k)

set_option maxHeartbeats 600000 in
theorem taylor_direction :
    taylor B q (fun u => fderiv ℝ (D.trial j x) u h) =
      direction w a q (report B D q) (1 ⊗ₜ[ℝ] root w a h)
        (reportDerivative B D q h) x (fun _ => a) j := by
  let u := coefficient B.residue.toLinearMap q
  let y := Function.update x 0 a
  let m := fun i v => D.microGap j x v h i
  let k := fun i v => D.coarseGap j x v h i
  have hm (i) : AnalyticAt ℝ (m i) u :=
    (analytic_micro D h j x i u).sub (analytic_micro D h j y i u)
  have hk (i) : AnalyticAt ℝ (k i) u :=
    (analytic_coarse D h j x i u).sub (analytic_coarse D h j y i u)
  have he : (fun v => fderiv ℝ (D.trial j x) v h) = fun v =>
      (∑ i ∈ Step.input n j, m i v) + ∑ i ∈ box j, k i v :=
    funext fun v => D.derivative j x v h
  rw [he,taylor_add B q ((Step.input n j).analyticAt_fun_sum (f := m) (fun i _ => hm i))
    ((box j).analyticAt_fun_sum (f := k) (fun i _ => hk i)),finsum B q _ m hm,
    finsum B q _ k hk,direction]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · unfold m Step.microGap
    rw [taylor_sub B q (analytic_micro D h j x i _) (analytic_micro D h j (Step.changed a x) i _),
      taylor_micro,taylor_micro]
    rfl
  unfold k Step.coarseGap
  rw [taylor_sub B q (analytic_coarse D h j x i _) (analytic_coarse D h j (Step.changed a x) i _),
    taylor_coarse,taylor_coarse]
  rfl

end UniqueCFT.Report.Arc.Wide
end
