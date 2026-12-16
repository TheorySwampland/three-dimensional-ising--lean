module

public import UniqueCFT.Lattice.Report.Null.Resampling.Exchange

/-! Consistency is a homogeneous linear relation in the radial
coordinates. Replacing only an inner word changes the energy by
exactly the inner energy difference in the induced exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial Instrument
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y]
    (w : Weight) (a : Y)

def Compatible (q : A ⊗[ℝ] Space Y) : Prop :=
  ∀ ⦃i j : ℕ⦄ (hij : i ≤ j) (x : Site → Y) (z : Word Y j) (u : Word Y i),
    energy w a q j x (renew z u) - energy w a q j x z =
      energy w a q i (overwrite (box j) x z) u -
        energy w a q i (overwrite (box j) x z) (part hij z)

variable (B : Base A) (q : A ⊗[ℝ] Space Y) {i j : ℕ}

theorem score_exterior {x y : Site → Y} (h : ∀ t, t ∉ box i → x t = y t) (u : Word Y i) :
    score w x u (fun _ => a) = score w y u (fun _ => a) := by
  have he (v : Word Y i) : overwrite (box i) x v = overwrite (box i) y v := by
    funext t
    by_cases ht : t ∈ box i
    · simp [overwrite,ht]
    simp [overwrite,ht,h t ht]
  unfold score ordered
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [increment,he]

theorem mass_exterior {x y : Site → Y} (h : ∀ t, t ∉ box i → x t = y t) (u : Word Y i) :
    mass B w a q i x u = mass B w a q i y u := by
  have he (v : Word Y i) : p B w a q i x v = p B w a q i y v := by
    simp only [p,finite,total,score_exterior w a h]
  have hf (v : Word Y i) :
      exponential B w a q i x v = exponential B w a q i y v := by
    simp only [exponential,delta,energy,score_exterior w a h]
  simp only [mass,correction,reciprocal,normalizer,he,hf]

theorem mass_renew (hij : i ≤ j) (x : Site → Y) (z : Word Y j) (u v : Word Y i) :
    mass B w a q i (overwrite (box j) x (renew z u)) v =
      mass B w a q i (overwrite (box j) x z) v := by
  rw [overwrite_renew hij]
  exact mass_exterior w a B q (fun t ht => by simp [overwrite,ht]) v

end UniqueCFT.Report.Null.Resampling
end
