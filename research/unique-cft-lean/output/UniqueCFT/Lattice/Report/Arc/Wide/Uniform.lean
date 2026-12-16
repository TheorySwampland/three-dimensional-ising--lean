module

public import UniqueCFT.Lattice.Report.Arc.Balance
public import UniqueCFT.Lattice.Report.Arc.Wide.Edge
public import UniqueCFT.Lattice.Report.Arc.WideLimit
public import UniqueCFT.Lattice.Report.Arc.ShiftRule
public import UniqueCFT.Lattice.Report.Arc.SiteTail
import Mathlib.Tactic.Positivity

/-! Uniform summability of the change in the posterior when only
the output at the origin is varied. Each coefficient is handled
using a single real row of the normalized wide trial. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null TensorProduct
open Radial (Weight Space Step)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Null.Base A} {n : ℕ} {w : Weight}

local instance (priority := high) (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

theorem uniform_scalar {M : ℕ} (hM : 0 < M) (hn : 0 < n)
    {F : Row Y} {R : Module.End ℝ ↥(localized Y)}
    (hg : Posterior.growth F) (hc : Continuous R)
    (hs : ∀ i : Site, ∀ v, R (shiftMap Y (n • i) v) = shiftMap Y i (R v))
    (ha : Accurate F R M) {a : Y} {x e : Site → Y}
    (he : Exclusion F n a x e) (f : ↥(localized Y)) :
    ∃ b : Site → ℝ, Summable b ∧ ∀ (j : ℕ) (i : Site), latticeRadius i ≤ j+2 →
      |F j x e (shiftMap Y (n • i) f).val -
        F j (Function.update x 0 a) e (shiftMap Y (n • i) f).val| ≤ b i := by
  obtain ⟨C,hC,hu⟩ := bulk hg hc hs hn hM ha a f
  obtain ⟨D,hD,hv⟩ := edge he hg hn M f
  refine ⟨fun i => (C+D)*Path.tail i,Path.tail_summable.mul_left _,fun j i hi => ?_⟩
  apply Path.majorize
  rcases le_or_gt (2*M*(n*latticeRadius i+1)) j with hj|hj
  · exact (hu j i hj x e).trans (le_add_of_nonneg_right hD)
  exact (hv j i hi hj).trans (le_add_of_nonneg_left hC)

section
variable [Fintype Y] {a : Y} {q : A ⊗[ℝ] Space Y} {T : Reading B n Y}

theorem row_growth (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)
    (l : A →ₗ[ℝ] ℝ) : Posterior.growth (row w a q T l) := by
  obtain ⟨d,C,hC,h⟩ := estimate w a q T l
  refine ⟨d,C,hC,fun j x e f hf => ?_⟩
  rw [row_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z _ => ?_).trans (h j x e))
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf _)

def shiftMean (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (T : Reading B n Y) (j : ℕ) (x e : Site → Y) (i : Site) (V : Local A Y) :=
  expect w a q T j x e (fun y => eval y (shiftA A Y (n • i) V))

def difference (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (T : Reading B n Y) (j : ℕ) (x e : Site → Y) (i : Site) (V : Local A Y) :=
  shiftMean w a q T j x e i V - shiftMean w a q T j (Function.update x 0 a) e i V

def Envelope (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)
    (x e : Site → Y) (V : Local A Y) : Prop :=
  ∀ l : A →ₗ[ℝ] ℝ, ∃ b : Site → ℝ, Summable b ∧ ∀ (j : ℕ) (i : Site), latticeRadius i ≤ j+2 →
    |l (difference w a q T j x e i V)| ≤ b i

omit [FiniteDimensional ℝ A] in
private theorem shiftMean_tmul (j : ℕ) (x e : Site → Y) (i : Site) (c : A)
    (f : ↥(localized Y)) (l : A →ₗ[ℝ] ℝ) :
    l (shiftMean w a q T j x e i (c ⊗ₜ[ℝ] f)) =
      row w a q T (l.comp (LinearMap.mulRight ℝ c)) j x e (shiftMap Y (n • i) f).val := by
  simp only [shiftMean,expect,map_sum,shift_tmul,eval_tmul,row_apply,
    mul_smul_comm,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [FiniteDimensional ℝ A] in
theorem envelope_of_scalar (x e : Site → Y)
    (h : ∀ (l : A →ₗ[ℝ] ℝ) (f : ↥(localized Y)), ∃ b : Site → ℝ, Summable b ∧
      ∀ (j : ℕ) (i : Site), latticeRadius i ≤ j+2 →
        |row w a q T l j x e (shiftMap Y (n • i) f).val -
          row w a q T l j (Function.update x 0 a) e (shiftMap Y (n • i) f).val| ≤ b i)
    (V : Local A Y) : Envelope w a q T x e V := by
  intro l
  induction V using TensorProduct.inductionOn with
  | tmul c f =>
    simpa only [difference,map_sub,shiftMean_tmul] using h (l.comp (LinearMap.mulRight ℝ c)) f
  | add v u hv hu =>
    obtain ⟨b,hb,ht⟩ := hv
    obtain ⟨d,hd,hs⟩ := hu
    refine ⟨b+d,hb.add hd,fun j i hi => ?_⟩
    have hh (v u : Local A Y) (z : Site → Y) : shiftMean w a q T j z e i (v+u) =
        shiftMean w a q T j z e i v + shiftMean w a q T j z e i u := by
      simp only [shiftMean,map_add,expect_add]
    rw [difference,hh,hh,add_sub_add_comm,map_add]
    exact (abs_add_le _ _).trans (add_le_add (ht j i hi) (hs j i hi))

end

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {a : P.menu.A} (D : Step P n w a) {q : A ⊗[ℝ] Space P.menu.A} {T : Reading B n P.menu.A}

theorem uniform_of_exclusion (hu : Resampling.realPart B q ∈ D.inputs)
    (ht : T.Matches D q) (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    {x e : Site → P.menu.A}
    (he : ∀ (l : A →ₗ[ℝ] ℝ), Exclusion (row w a q T l) n a x e)
    (V : Local A P.menu.A) : Envelope w a q T x e V := by
  have h := Posterior.solved D hu ht hc.compatible ho
  obtain ⟨M,hM,hv⟩ := rapid D hu ht hc.compatible ho
  apply envelope_of_scalar x e _ V
  intro l f
  let R := (coefficient l).comp (((Posterior.reverse w a q T).restrictScalars ℝ).comp
    (TensorProduct.mk ℝ A ↥(localized P.menu.A) 1))
  have hr : Continuous R := h.continuous 1 l
  have hs (i : Site) (v : ↥(localized P.menu.A)) :
      R (shiftMap _ (n • i) v) = shiftMap _ i (R v) := by
    change coefficient l (Posterior.reverse w a q T (1 ⊗ₜ[ℝ] shiftMap _ (n • i) v)) =
      shiftMap _ i (coefficient l (Posterior.reverse w a q T (1 ⊗ₜ[ℝ] v)))
    rw [← shift_tmul,← h.shift hc ho,shiftA,coefficient_baseChange]
  refine uniform_scalar hM D.positive (row_growth w a q T l) hr hs ?_ (he l) f
  obtain ⟨C,hC,hh⟩ := hv l 5
  refine ⟨C,hC,fun j m hj z y v hf hb => ?_⟩
  have hd := hh j m hj z y v hf hb
  rw [map_sub,←row_expect,eval_coefficient] at hd
  exact hd

end UniqueCFT.Report.Arc.Wide
end
