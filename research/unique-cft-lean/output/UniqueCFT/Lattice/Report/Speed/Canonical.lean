module

public import UniqueCFT.Lattice.Report.Projection.Bracket

/-! At a general vector of the ambient sequence space, radial readings
need not determine the coordinates. The canonical vectors, including
translated insertions and the derivatives of the true step, have no
such ambiguity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open QFTModel.Ising3D
open scoped Classical

variable {A : Type} [Fintype A]

def Canonical (w : Weight) (a : A) (u : Space A) : Prop :=
  ∀ (k : ℕ) (y : Table A k), u k y = w.value^k * layer a (fun x => read w x u) k y

namespace Canonical

variable {w : Weight} {a : A} {u v : Space A}

set_option synthInstance.maxHeartbeats 100000 in
theorem zero : Canonical w a 0 := by
  intro k y
  change (0:ℝ) = _
  cases k <;> simp [layer]

theorem add (hu : Canonical w a u) (hv : Canonical w a v) : Canonical w a (u+v) := by
  intro k y
  change u k y + v k y = _
  rw [hu,hv]
  cases k <;> simp only [layer,map_add,add_sub_add_comm,mul_add]

theorem sum {I : Type*} {f : I → Space A} (S : Finset I)
    (h : ∀ i ∈ S, Canonical w a (f i)) : Canonical w a (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (w := w) (a := a))
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem bracket {r C : ℝ} {f : (Site → A) → ℝ} (hw : w.value^2*r<1)
    (hf : Projection.Decay r C f) (a : A) : Canonical w a (Projection.bracket w a f) := by
  intro k y
  have he : (fun x => read w x (Projection.bracket w a f)) = Projection.total a f :=
    funext (hf.read_bracket hw a)
  rw [he,hf.bracket_apply hw a]

theorem ext (hu : Canonical w a u) (hv : Canonical w a v)
    (h : ∀ x, read w x u = read w x v) : u = v := by
  apply lp.ext
  funext k y
  rw [hu,hv,show (fun x => read w x u) = fun x => read w x v from funext h]

end Canonical
end UniqueCFT.Report.Radial
end
