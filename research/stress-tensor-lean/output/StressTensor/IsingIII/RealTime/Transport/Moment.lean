module

public import StressTensor.IsingIII.RealTime.Joint.Field
public import Mathlib.Data.List.OfFn

/-! Product tests with one stress insertion. Both lists of real magnetic
tests retain their original indexing when relabeled. This allows the two
moments to be compared at the same arity and the same marked position. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Transport

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily JointField JointDistribution)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT
open StressTensor.IsingIII.RealTime.Oscillation (complexify conjugate)
open scoped InnerProductSpace ComplexConjugate SchwartzMap

def mark {n : ℕ} (k : Fin n) (i j : Fin 3) : Fin n → Label :=
  fun u => if u = k then some (i,j) else none

/-- The stress slot carries no magnetic factor. Both tensor coefficients
refer to columns of the forward real matrix. -/
def Moments (W : JointDistribution 2 Label) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (p : Point 2 → Point 2) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (k : Fin n) (f g : Fin n → 𝓢(Point 2, ℂ)),
    (∀ u x, g u x = (if u = k then (1 : ℂ) else (c : ℂ)) * f u (p x)) →
    ∀ i j : Fin 3, W n (mark k i j) (SchwartzMap.productTensor f) =
      ∑ a, ∑ b, ((L a i : ℂ) * (L b j : ℂ)) * W n (mark k a b) (SchwartzMap.productTensor g)

variable (u v : List RealTest) (σ : RealTest → RealTest)

def position : Fin (u.length + (v.length + 1)) := Fin.natAdd u.length 0

theorem left_ne (i : Fin u.length) : i.castAdd (v.length + 1) ≠ position u v := by
  intro he
  have hv := congrArg Fin.val he
  simp only [Fin.val_castAdd, position, Fin.val_natAdd, Fin.val_zero, add_zero] at hv
  exact i.isLt.ne hv

theorem right_ne (i : Fin v.length) : Fin.natAdd u.length i.succ ≠ position u v := by
  intro he
  have hv := congrArg Fin.val he
  simp only [position, Fin.val_natAdd, Fin.val_succ, Fin.val_zero, add_zero] at hv
  omega

def surround (f : 𝓢(Point 2, ℂ)) : Fin (u.length + (v.length + 1)) → 𝓢(Point 2, ℂ) :=
  Fin.append (fun i => complexify (σ (u.get i)))
    (Fin.cons f (fun j => complexify (σ (v.get j))))

def letters : List (JointField.Letter 2 Label) :=
  u.map fun f => (none, complexify f)

theorem marked_list (f : 𝓢(Point 2, ℂ)) (i j : Fin 3) :
    List.ofFn (fun t => (mark (position u v) i j t, surround u v σ f t)) =
      letters (u.map σ) ++ (some (i,j),f) :: letters (v.map σ) := by
  let e : RealTest → JointField.Letter 2 Label := fun r => (none, complexify (σ r))
  have he : (fun t => (mark (position u v) i j t, surround u v σ f t)) =
      Fin.append (e ∘ u.get) (Fin.cons (some (i,j),f) (e ∘ v.get)) := by
    funext t
    induction t using Fin.addCases with
    | left t =>
      rw [mark, ite_eq_right (left_ne u v t), surround, Fin.append_left, Fin.append_left]
      rfl
    | right t =>
      induction t using Fin.cases with
      | zero =>
        rw [mark, position, ite_eq_left rfl, surround, Fin.append_right, Fin.append_right,
          Fin.cons_zero, Fin.cons_zero]
      | succ t =>
        rw [mark, ite_eq_right (right_ne u v t), surround, Fin.append_right, Fin.append_right,
          Fin.cons_succ, Fin.cons_succ]
        rfl
  rw [he, List.ofFn_fin_append, List.ofFn_succ]
  change List.ofFn (e ∘ u.get) ++ (some (i,j),f) :: List.ofFn (e ∘ v.get) = _
  rw [← List.map_ofFn, ← List.map_ofFn, List.ofFn_get, List.ofFn_get, letters, letters,
    List.map_map, List.map_map]
  rfl

theorem surround_transform {p : Point 2 → Point 2} {c : ℝ}
    (hσ : ∀ (r : RealTest) (x : Point 2), σ r x = c * r (p x))
    {f g : 𝓢(Point 2, ℂ)} (hg : ∀ x, g x = f (p x))
    (t : Fin (u.length + (v.length + 1))) (x : Point 2) :
    surround u v σ g t x =
      (if t = position u v then (1 : ℂ) else (c : ℂ)) * surround u v id f t (p x) := by
  induction t using Fin.addCases with
  | left t =>
    simp only [ite_eq_right (left_ne u v t), surround, Fin.append_left,
      Oscillation.complexify_apply, hσ, Complex.ofReal_mul, id_eq]
  | right t =>
    induction t using Fin.cases with
    | zero =>
      simp only [position, ite_true, surround, Fin.append_right, Fin.cons_zero,
        hg, one_mul]
    | succ t =>
      simp only [ite_eq_right (right_ne u v t), surround, Fin.append_right, Fin.cons_succ,
        Oscillation.complexify_apply, hσ, Complex.ofReal_mul, id_eq]

end StressTensor.IsingIII.RealTime.Transport
end
