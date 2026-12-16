module

public import UniqueCFT.Lattice.Report.Arc.SingleChange
public import UniqueCFT.Lattice.Report.Arc.ClosedTransfer

/-! A one-site ratio determines every finite word ratio. Iterating
the exact reweighting formula keeps each successive factor inside
the same reverse conditional reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Instrument Radial Filter
open Null.Resampling (Word)
open scoped Classical TensorProduct Topology

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Null.Base A} {n : ℕ} {w : Weight} {a : Y}
    {q u : A ⊗[ℝ] Space Y} {T : Reading B n Y}

def CellLaw (w : Weight) (a : Y) (q u : A ⊗[ℝ] Space Y) (T : Reading B n Y) : Prop :=
  ∀ (m : ℕ) (x : Site → Y) (v : Word Y m) (i : ↥(box m)) (c : Y),
    Resampling.mass B w a u m x (Function.update v i c) =
      Resampling.mass B w a u m x v *
        eval (overwrite (box m) x v) (reverse w a q T (single T i.val (v i) c))

theorem Solved.ratio_self (h : Solved w a q T) (m : ℕ) (x : Site → Y) :
    eval x (reverse w a q T (ratio T m x ((box m).restrict x))) = 1 := by
  refine RowLimit.unique (h.limit (ratio T m x ((box m).restrict x)) x x) ?_
  intro l
  refine tendsto_const_nhds.congr fun j => ?_
  simp only [expect,Posterior.ratio_self,mul_one,mass_total]

theorem CellLaw.word (hu : CellLaw w a q u T) (h : Solved w a q T) : WordLaw w a q u T := by
  intro m x v
  let z := (box m).restrict x
  let P := fun y : Word Y m => Resampling.mass B w a u m x y =
      Resampling.mass B w a u m x z * eval x (reverse w a q T (ratio T m x y))
  have hb : P z := by
    unfold P z
    rw [h.ratio_self,mul_one]
  have hs (y : Word Y m) (i : ↥(box m)) (c : Y) (hy : P y) : P (Function.update y i c) := by
    have hh := h.word_change m x y (ratio T m (overwrite (box m) x y) (Function.update y i c))
    rw [ratio_chain,single_ratio] at hh
    unfold P at *
    rw [hu m x y i c,hy,mul_assoc,hh]
  let write := fun (s : Finset ↥(box m)) (i : ↥(box m)) => if i ∈ s then v i else z i
  have ht (s : Finset ↥(box m)) : P (write s) := by
    induction s using Finset.induction_on with
    | empty => simpa only [write,Finset.notMem_empty,ite_eq_right,not_false_eq_true] using hb
    | @insert i s _ ih =>
      have he : write (insert i s) = Function.update (write s) i (v i) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [write]
        simp [write,hj]
      rw [he]
      exact hs _ _ _ ih
  have he : write Finset.univ = v := funext fun _ => by simp [write]
  exact he ▸ ht Finset.univ

theorem CellLaw.extended (hu : CellLaw w a q u T) (h : Solved w a q T)
    (hc : Resampling.Compatible w a q) (ho : Odd n)
    {f : Local A Y} (hf : f ∈ Resampling.extended B w a q) :
    reverse w a q T f ∈ Resampling.extended B w a u :=
  extended_of_project B w a q u h.continuous (Odd.pos ho)
    ((hu.word h).project_reverse h hc ho) hf

end UniqueCFT.Report.Arc.Posterior
end
