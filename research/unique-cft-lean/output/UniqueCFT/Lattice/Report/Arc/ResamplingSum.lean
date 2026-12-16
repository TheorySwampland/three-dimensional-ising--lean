module

public import UniqueCFT.Lattice.Report.Arc.Derivative
public import UniqueCFT.Lattice.Report.Arc.Root
public import UniqueCFT.Lattice.Report.Arc.RatioEnergy

/-! A bracket direction gives a sum of spatial insertions in each
finite-word covariance. All statements are coefficientwise, so there
is no topology to choose on the finite algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y}
    {V : A ⊗[ℝ] ↥(localized Y)}

open Instrument (overwrite)

theorem Ratio.energy_sum (h : Ratio w a V q)
    (k : ℕ) (e : Site → Y) (z : Resampling.Word Y k) (l : A →ₗ[ℝ] ℝ) :
    HasSum (fun i : Site => l (eval (overwrite (box k) e z) (shiftA A Y i V) -
      eval (overwrite (box k) e (fun _ => a)) (shiftA A Y i V)))
      (l (Resampling.energy w a q k e z)) := by
  simp only [shiftA_eval,map_sub,eval_coefficient,Resampling.energy_apply]
  exact Ratio.word_sum (h l) e z (fun _ => a)

theorem Represents.energy_sum (h : Represents w a V q)
    (k : ℕ) (e : Site → Y) (z : Resampling.Word Y k) (l : A →ₗ[ℝ] ℝ) :
    HasSum (fun i : Site => l (eval (overwrite (box k) e z) (shiftA A Y i V) -
      eval (overwrite (box k) e (fun _ => a)) (shiftA A Y i V)))
      (l (Resampling.energy w a q k e z)) :=
  h.ratio.energy_sum k e z l

theorem covariance_sum {I K : Type} [Fintype I] (w f : I → A) (l : A →ₗ[ℝ] ℝ)
    {g : K → I → A} {G : I → A}
    (hs : ∀ i, ∀ d : A →ₗ[ℝ] ℝ, HasSum (fun k => d (g k i)) (d (G i))) :
    HasSum (fun k => l (covariance w f (g k))) (l (covariance w f G)) := by
  let c := fun i => w i * (f i - ∑ j, w j * f j)
  have h (i : I) (_ : i ∈ Finset.univ) :
      HasSum (fun k => l (c i * g k i)) (l (c i * G i)) :=
    hs i (l.comp (LinearMap.mulLeft ℝ (c i)))
  have ht := hasSum_sum h
  simp only [←map_sum] at ht
  exact ht

namespace Posterior

variable {b : Base A} {n : ℕ} {T : Reading b n Y}
    {u : A ⊗[ℝ] Space Y}

theorem energy_sum (h : Ratio w a V u) (q : A ⊗[ℝ] Space Y)
    (T : Reading b n Y) (j : ℕ) (x e : Site → Y) (f : (Site → Y) → A)
    (l : A →ₗ[ℝ] ℝ) :
    HasSum (fun i : Site => l (
      expect w a q T j x e (fun y => f y * eval y (shiftA A Y i V)) -
      expect w a q T j x e f * expect w a q T j x e (fun y => eval y (shiftA A Y i V))))
      (l (pairing w a q T j x e f (Resampling.energy w a u (size n j) e))) := by
  let K := size n j
  let F := fun i v => eval (overwrite (box K) e v) (shiftA A Y i V)
  let C := fun i => eval (overwrite (box K) e (fun _ => a)) (shiftA A Y i V)
  have ht := covariance_sum (mass w a q T j x e)
    (fun v => f (overwrite (box K) e v)) l (g := fun i v => F i v - C i)
    (G := Resampling.energy w a u K e) (h.energy_sum K e)
  refine ht.congr_fun fun i => ?_
  have he := pairing_const w a q T j x e f (C i)
  have hi := pairing_apply w a q T j x e f (fun y => eval y (shiftA A Y i V))
  exact congrArg l ((map_sub (pairing w a q T j x e f) (F i) (fun _ => C i)).trans
    ((congrArg (_ - ·) he).trans ((sub_zero _).trans hi))).symm

end Posterior

end UniqueCFT.Report.Arc
end
