module

public import UniqueCFT.Lattice.Report.Speed.Source
public import UniqueCFT.Lattice.Report.Speed.Screen
public import UniqueCFT.Lattice.Report.Speed.Expansion

/-! The exact derivative of a finite trial. The first term inserts
one translated density per fine cell. The second differentiates the
gain in each coarse output factor. Both use the same reverse table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Real Speed
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a) (j : ℕ)
    (x : Site → P.menu.A) (u h : Space P.menu.A)

def response (k : Site) (z : Site → P.menu.A) :=
  fderiv ℝ (D.logLetter (fun i => z (Formula.offset n k i).val) (x k)) u h

theorem response_reads (k : Site) : Reads (Seam.cell n k) (D.response x u h k) := by
  intro z z' he
  have hh : (fun i => z (Formula.offset n k i).val) = (fun i => z' (Formula.offset n k i).val) :=
    funext fun i => he _ (Formula.offset n k i).property
  rw [response,response,hh]

theorem response_bound {C : ℝ}
    (hc : ∀ z b, FirstOrder (D.logLetter z b) (P.region w) C)
    (hu : u ∈ P.region w) (k : Site) (z : Site → P.menu.A) :
    |D.response x u h k z| ≤ C * ‖h‖ :=
  ((fderiv ℝ (D.logLetter (fun i => z (Formula.offset n k i).val) (x k)) u).le_opNorm h).trans
    (mul_le_mul_of_nonneg_right ((hc _ _).bound _ hu) (norm_nonneg _))

set_option synthInstance.maxHeartbeats 100000 in
theorem logWeight_deriv (z : ↥(input n j) → P.menu.A) :
    fderiv ℝ (D.logWeight j x z) u h =
      (∑ i ∈ input n j, source w a h i (Update.fill (input n j) a z)) +
      ∑ k ∈ box j, D.response x u h k (Update.fill (input n j) a z) := by
  let L := score w (fun _ => a) z (fun _ => a)
  let F := fun k => D.logLetter (table (a := a) n j z k) (x k)
  have hd (k) : DifferentiableAt ℝ (F k) u := (D.logLetter_analytic _ _ _).differentiableAt
  have hh : HasFDerivAt (D.logWeight j x z)
      (L + ∑ k ∈ box j, fderiv ℝ (F k) u) u :=
    L.hasFDerivAt.add (HasFDerivAt.fun_sum (u := box j) fun k _ => (hd k).hasFDerivAt)
  rw [hh.fderiv,add_apply,sum_apply,← score_source]
  rfl

def micro (i : Site) := D.expect j x u (source w a h i)

def coarse (k : Site) := D.expect j x u (D.response x u h k)

theorem logPartition_deriv :
    fderiv ℝ (D.logPartition j x) u h =
      (∑ i ∈ input n j, D.micro j x u h i) + ∑ k ∈ box j, D.coarse j x u h k := by
  have : Nonempty P.menu.A := ⟨a⟩
  have he : fderiv ℝ (D.logPartition j x) u h =
      (D.posterior j x u).mean (fun z => fderiv ℝ (D.logWeight j x z) u h) :=
    free_deriv (f := D.logWeight j x) (fun z v => (D.logWeight_analytic j x z v).differentiableAt)
      u h
  simp only [he,logWeight_deriv,Law.mean_add]
  apply congrArg₂ (· + ·)
  · exact Law.mean_sum _ _ (fun i z => source w a h i (Update.fill (input n j) a z))
  · exact Law.mean_sum _ _ (fun i z => D.response x u h i (Update.fill (input n j) a z))

def changed (a : P.menu.A) (x : Site → P.menu.A) := Function.update x 0 a

theorem changed_off (i : Site) (hi : i ≠ 0) : x i = changed a x i :=
  (Function.update_of_ne hi _ _).symm

def microGap (i : Site) := D.micro j x u h i - D.micro j (changed a x) u h i

def coarseGap (i : Site) := D.coarse j x u h i - D.coarse j (changed a x) u h i

theorem derivative :
    fderiv ℝ (D.trial j x) u h =
      (∑ i ∈ input n j, D.microGap j x u h i) + ∑ k ∈ box j, D.coarseGap j x u h k := by
  rw [trial_deriv,Function.update_eq_self,sub_apply,logPartition_deriv,logPartition_deriv]
  simp only [microGap,coarseGap,changed,Finset.sum_sub_distrib]
  ring

end UniqueCFT.Report.Radial.Step
end
