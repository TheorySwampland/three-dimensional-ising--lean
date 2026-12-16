module

public import UniqueCFT.Lattice.Report.Spatial.Menu
public import UniqueCFT.Lattice.Report.Spatial.CubeAction
public import UniqueCFT.Lattice.Report.Spatial.Relabel
public import UniqueCFT.Lattice.Report.Null.RelabelSpan
public import UniqueCFT.Lattice.Report.Null.RelabelSpin
public import UniqueCFT.Lattice.Report.Null.Resampling.RegularSpan
public import UniqueCFT.Lattice.Report.Projection.ReadPull

/-! The closed linear space of compatible specifications that are
normalized at the root and invariant under both spin reversal and
the simultaneous cubic action on sites and letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial

open QFTModel.Ising3D Radial Null Null.Resampling Instrument
open scoped Classical Topology

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    (G : MenuAction Cube.action P.menu) (w : Weight) (a : P.menu.A)

structure Admissible (v : Space P.menu.A) : Prop where
  normalized : ∀ x : Site → P.menu.A, x 0 = a → read w x v = 0
  consistent : Consistent w a v
  spin : (Relabel.spin P.menu.flip P.menu.involutive).Symmetric w v
  cube : ∀ g, (Cube.action.relabel G.act g).Symmetric w v

def sector : Submodule ℝ (Space P.menu.A) :=
  (Submodule.span ℝ {v | Admissible G w a v}).topologicalClosure

variable {G w a} {v : Space P.menu.A}

theorem Admissible.mem (h : Admissible G w a v) : v ∈ sector G w a :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span h)

theorem sector_closed (G : MenuAction Cube.action P.menu) (w : Weight) (a : P.menu.A) :
    IsClosed (sector G w a : Set (Space P.menu.A)) :=
  isClosed_closure

private theorem test_zero (h : v ∈ sector G w a) (f : Space P.menu.A →L[ℝ] ℝ)
    (hf : ∀ u, Admissible G w a u → f u = 0) : f v = 0 :=
  (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (show
    {u | Admissible G w a u} ⊆ (f.ker : Set (Space P.menu.A)) from fun _ hu => hf _ hu))
      f.isClosed_ker) h

theorem sector_admissible (h : v ∈ sector G w a) : Admissible G w a v := by
  refine ⟨fun x hx => test_zero h (read w x) (fun _ hu => hu.normalized x hx),?_,
    Relabel.symmetric_of_span (fun _ hu => Admissible.spin hu) h,
    fun g => Relabel.symmetric_of_span (fun _ hu => Admissible.cube hu g) h⟩
  intro k x z d c
  let D := (score w x (Function.update z d c) (fun _ => a) - score w x z (fun _ => a)) -
    (read w (Allowed.evaluation d.val (overwrite (box k) x z) c) -
      read w (Allowed.evaluation d.val (overwrite (box k) x z) (z d)))
  exact sub_eq_zero.mp (test_zero h D (fun _ hu => sub_eq_zero.mpr (hu.consistent x z d c)))

theorem admissible_of_state (h : v ∈ P.states w a)
    (hc : ∀ g, (Cube.action.relabel G.act g).Symmetric w v) : Admissible G w a v := by
  refine ⟨?_,consistent_of_span w a (Submodule.le_topologicalClosure _
    (Submodule.subset_span h)),P.spin_symmetric h,hc⟩
  intro x hx
  refine closure_minimal ?_ (read w x).isClosed_ker h
  rintro _ ⟨_,W,rfl⟩
  exact (W.read_radial w a x).trans (W.q_zero a hx)

theorem Admissible.read_fixed (h : Admissible G w a v) (x : Site → P.menu.A) :
    read w x (Projection.symmetry P w a v) = read w x v := by
  have he := h.spin x (x 0) a
  change read w (Function.update (P.menu.flip ∘ x) 0 (P.menu.flip (x 0))) v -
    read w (Function.update (P.menu.flip ∘ x) 0 (P.menu.flip a)) v = _ at he
  rw [← Projection.Recoding.update_turn,← Projection.Recoding.update_turn,
    Function.update_eq_self,h.normalized _ (Function.update_self ..),sub_zero] at he
  rw [Projection.read_symmetry,he,smul_eq_mul]
  ring

end UniqueCFT.Report.Spatial
end
