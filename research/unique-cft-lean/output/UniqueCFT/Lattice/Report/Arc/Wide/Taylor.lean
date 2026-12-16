module

public import UniqueCFT.Lattice.Report.Arc.TaylorRing
public import UniqueCFT.Lattice.Report.Arc.TaylorExp
public import UniqueCFT.Lattice.Report.Arc.Wide
public import UniqueCFT.Lattice.Report.Arc.Report
import Mathlib.Tactic.Ring

/-! Taylor evaluation of the actual trial posterior. A common
normalizer turns the real score exponentials into finite-algebra
resampling masses. This factor cancels in the full posterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {Y : Type} [Fintype Y]

def factor (B : Base A) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (k : ℕ) (e : Site → Y) :=
  total w e (fun _ : ↥(box k) => a) (Resampling.realPart B q) • Resampling.normalizer B w a q k e

theorem taylor_score (B : Base A) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (k : ℕ) (e : Site → Y) (z : Resampling.Word Y k) :
    taylor B q (fun u => Real.exp (score w e z (fun _ => a) u)) =
      factor B w a q k e * Resampling.mass B w a q k e z := by
  rw [taylor_exp]
  change Real.exp (score w e z (fun _ => a) (Resampling.realPart B q)) •
    Resampling.exponential B w a q k e z = _
  have hh : Resampling.normalizer B w a q k e * Resampling.reciprocal B w a q k e = 1 :=
    (mul_comm _ _).trans (Resampling.reciprocal_mul _ _ _ _ _ _)
  rw [factor,Resampling.mass,Resampling.correction,smul_mul_assoc,mul_smul_comm,
    ← mul_assoc,hh,one_mul,smul_smul,Resampling.p,finite,mul_div_cancel₀ _
      (total_pos _ _ _ _).ne']

variable {n : ℕ} {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {w : Weight} {a : P.menu.A} (B : Base A) (D : Step P n w a)
    (q : A ⊗[ℝ] Space P.menu.A) (j : ℕ) (x : Site → P.menu.A)
    (z : Resampling.Word P.menu.A (size n j))

theorem taylor_prob :
    taylor B q (fun u => D.prob j x u z) = likelihood a (report B D q) j x z := by
  exact taylor_finprod B q (box j) (fun i => probability D (panel n j a z i) (x i))
    (fun _ _ => probability_analytic D _ _ _)

theorem taylor_weight :
    taylor B q (fun u => Real.exp (D.logWeight j x z u)) =
      factor B w a q (size n j) (fun _ => a) *
        weight w a q (report B D q) j x (fun _ => a) z := by
  have hp : AnalyticAt ℝ (fun u => D.prob j x u z) (coefficient B.residue.toLinearMap q) :=
    Finset.analyticAt_fun_prod (box j) (f := fun i => probability D (panel n j a z i) (x i))
      (fun _ _ => probability_analytic D _ _ _)
  simp_rw [D.exp_logWeight]
  rw [taylor_mul B q (((score w (fun _ => a) z (fun _ => a)).analyticAt _).rexp') hp,
    taylor_score,taylor_prob,weight,mul_assoc]

theorem taylor_mass :
    taylor B q (fun u => (D.posterior j x u).mass z) =
      mass w a q (report B D q) j x (fun _ => a) z := by
  let W := fun (z : Resampling.Word P.menu.A (size n j)) u => Real.exp (D.logWeight j x z u)
  let Z := fun u => ∑ v, W v u
  have hw (v) : AnalyticAt ℝ (W v) (coefficient B.residue.toLinearMap q) :=
    (D.logWeight_analytic j x v _).rexp'
  have hz : AnalyticAt ℝ Z (coefficient B.residue.toLinearMap q) :=
    Finset.analyticAt_fun_sum _ fun v _ => hw v
  have hn : Z (coefficient B.residue.toLinearMap q) ≠ 0 :=
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨z,Finset.mem_univ _⟩).ne'
  apply (taylor_isUnit B q hz hn).mul_right_cancel
  change taylor B q (fun u => W z u / Z u) * _ = _
  rw [taylor_div_mul B q (hw z) hz hn]
  unfold Z W
  rw [taylor_sum B q _ hw]
  simp only [W,taylor_weight,← Finset.mul_sum]
  let T := report B D q
  let e := fun _ : Site => a
  let d := factor B w a q (size n j) e
  change d * weight w a q T j x e z = mass w a q T j x e z * (d * partition w a q T j x e)
  rw [mass,mul_mul_mul_comm,show normFactor w a q T j x e * d = d * normFactor w a q T j x e
    from mul_comm _ _]
  calc
    _ = d * (normFactor w a q T j x e * partition w a q T j x e) * weight w a q T j x e z := by
      rw [normFactor_mul,mul_one]
    _ = _ := by ring

end UniqueCFT.Report.Arc.Wide
end
