module

public import IsingI.WireBound.Field
public import IsingI.Wall.Grid
import IsingI.Barrier.GKS

/-! Enlargement of the ordinary finite domain preserves the field on
the original vertices and can only increase magnetization. -/

@[expose] public section
noncomputable section
namespace IsingI.Shell

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid WireBound

theorem coupling_eq (T : Finset Site) : Harnack.coupling (graph T) = Wall.J T := by
  rw [Wall.J_eq]
  have he : (graph T).edges Finset.univ = Finset.univ := by ext; simp
  funext x y
  rw [RandomCurrent.Graph.fieldCoupling, he]
  rfl

theorem mag_mono {t : ℝ} (ht : 0 ≤ t) {T S : Finset Site} (h : T ⊆ S)
    (o : Site) (r : ℕ) (x : Site) : mag t T o r x ≤ mag t S o r x := by
  by_cases hx : x ∈ T
  · rw [mag_of_mem t o r hx, mag_of_mem t o r (h hx), coupling_eq, coupling_eq]
    let e : ↥T ↪ ↥S :=
      ⟨fun i => ⟨i.val, h i.property⟩, fun _ _ he => Subtype.ext (congrArg (fun i : ↥S => i.val) he)⟩
    exact Barrier.mean_le_of_embedding e (Wall.J_nonneg T) (Wall.J_nonneg S)
      (boxField_nonneg ht T o r) (boxField_nonneg ht S o r)
      (fun _ _ => le_rfl) (fun _ => le_rfl) ⟨x, hx⟩
  · rw [show mag t T o r x = 0 from dite_eq_right hx]
    exact mag_nonneg ht _ _ _ _

end IsingI.Shell
end
