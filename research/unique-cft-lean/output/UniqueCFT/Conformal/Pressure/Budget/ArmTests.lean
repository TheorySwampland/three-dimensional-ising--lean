module

public import UniqueCFT.Conformal.Pressure.Budget.Paired
public import UniqueCFT.Conformal.Pressure.Budget.Swap
public import UniqueCFT.Entropy.Pulse.Variation.Arms
public import UniqueCFT.Entropy.Pulse.RailSchedule

/-!
# Compact matrix tests for a physical station

Transport the two arms independently and put the tests beside the
opposite rail and the end caps. Reflecting this whole family supplies
the second comparison with the same fixed arms.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Pulse Pulse.Variation Set
open UniqueCFT.Modular.Inclusion Pulse.Capped Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {N : Net H} {Ω : H} {U : Set Point}
    {R h τ k L a : ℝ} {i : Rails (2*R) L}

theorem arms_eq {u : Frames N Ω h τ k} (c : DiskSeam u R) (V : RailMotion N Ω R)
    (l p r : Path) : N.alg (arms R h τ k l p r) = (c.station V l p r).both := by
  rw [arms,alg_union _ (isOpen_railFrame R (transport_open _ _ _ _ (isOpen_pathArm _ _ _ _ _ _)))
    (isOpen_railFrame R (transport_open _ _ _ _ (transport_open _ _ _ _
      (isOpen_pathArm _ _ _ _ _ _))))]
  rfl

def imageTests (E : VonNeumannAlgebra H → VonNeumannAlgebra H) (F : Point → Point)
    (hf : Continuous F) (hm : Monotone E)
    (he : ∀ A, IsOpen A → E (N.alg A) = N.alg (F '' A))
    (ht : ∀ {S : ℕ → VonNeumannAlgebra H} {A : VonNeumannAlgebra H},
      Matrices atTop S A → Matrices atTop (fun n => E (S n)) (E A))
    (ho : IsOpen U) (d : CompactTests N U) : CompactTests N (F '' U) where
  seq n := E (d.seq n)
  matrices := by rw [← he _ ho]; exact ht d.matrices
  support n := by
    obtain ⟨A,ha,hA,h₀⟩ := d.support n
    obtain ⟨B,hb,h₁,h₂⟩ := exists_compact_between ha ho hA
    refine ⟨F '' B,hb.image hf,image_mono h₂,?_⟩
    have h₃ := hm (h₀.trans (N.mono h₁))
    rw [he _ isOpen_interior] at h₃
    exact h₃.trans (N.mono (image_mono interior_subset))

def moveTests (u : Frames N Ω h τ k) (w : Path) (ho : IsOpen U) (d : CompactTests N U) :
    CompactTests N (transport h τ k w '' U) :=
  imageTests (conjugate (u.op w)) (transport h τ k w) (by unfold transport Geometry.Pulse.move; fun_prop)
    (fun _ _ hv => conjugate_mono _ hv) (u.image w) (fun h => h.conjugate _) ho d

def railTests (V : RailMotion N Ω R) (ho : IsOpen U) (d : CompactTests N U) :
    CompactTests N (railFrame R '' U) :=
  imageTests (conjugate V.op) (railFrame R) (continuous_railFrame _)
    (fun _ _ hv => conjugate_mono _ hv) V.image (fun h => h.conjugate _) ho d

def switchedTests (D : CutData K.system) (a : ℝ) (ho : IsOpen U) (d : CompactTests G.net U) :
    CompactTests G.net (switchRails a '' U) := by
  let v := UniqueCFT.Modular.Table.translation D.translation (a,0,a)
  let J := reflection K
  exact imageTests (switched J v) (switchRails a) (switch_continuous a)
    (switched_mono J v) (fun _ hs => switched_alg J v (fun A _ =>
      UniqueCFT.Modular.Table.translate_eq (N := G.net) D.covariant (a,0,a) A) hs)
    (fun h => (J.J.image_matrices h).conjugate v) ho d

variable [TopologicalSpace.SeparableSpace H]

def armTests (v : Vacuum G.vacuum) {u : Frames G.net G.vacuum h τ k}
    (c : DiskSeam u R) (V : RailMotion G.net G.vacuum R)
    (hc : ∀ side w, Nonempty (CompactTests G.net (pathArm R h τ k side w)))
    (l p r : Path) : CompactTests G.net (arms R h τ k l p r) := by
  have : Nontrivial H := ⟨G.vacuum,0,fun h => by have hu := v.unit; simp [h] at hu⟩
  have hl := isOpen_pathArm R h τ k false l
  have hr := isOpen_pathArm R h τ k true r
  have hp := transport_open h τ k p hr
  have hx := transport_open h τ k l hl
  have hy := transport_open h τ k l hp
  exact paired (isOpen_railFrame R hx) (isOpen_railFrame R hy)
    (railTests V hx (moveTests u l hl (hc false l).some))
    (railTests V hy (moveTests u l hp (moveTests u p hr (hc true r).some)))
    (c.station V l p r).arms

def lowerArmTests (v : Vacuum G.vacuum) (d : RailSchedule G.net G.vacuum R)
    (hg : i.Guarded) (ho : IsOpen U) (ct : CompactTests G.net U)
    (hb : Apart (exterior G.net i) (G.net.alg U)) :
    CompactTests G.net ((i.lower ∪ tails (2*R) L) ∪ U) := by
  have : Nontrivial H := ⟨G.vacuum,0,fun h => by have hu := v.unit; simp [h] at hu⟩
  let t := d.tests L
  exact paired (i.open_lower.union (open_tails _ _)) ho
    (paired i.open_lower (open_tails _ _) (t.lower ⟨i,hg⟩).some t.cap.some
      ((t.data d.local_net).lower_cap ⟨i,hg⟩)) ct (by
        rw [alg_union _ i.open_lower (open_tails _ _)]
        exact hb.mono (le_join_right _ _) le_rfl)

def swappedArmTests (D : CutData K.system) (v : Vacuum G.vacuum)
    (d : RailSchedule G.net G.vacuum R) (hg : i.Guarded) (ho : IsOpen U)
    (ct : CompactTests G.net U) (hb : Apart (exterior G.net i) (G.net.alg U)) :
    CompactTests G.net ((i.swap.lower ∪ tails (2*R) L) ∪ switchRails (2*R) '' U) := by
  have : Nontrivial H := ⟨G.vacuum,0,fun h => by have hu := v.unit; simp [h] at hu⟩
  let t := d.tests L
  have hu : Apart (G.net.alg (i.upper ∪ tails (2*R) L)) (G.net.alg U) := by
    rw [alg_union _ i.open_upper (open_tails _ _)]
    exact hb.mono (join_mono le_rfl (le_join_right _ _)) le_rfl
  have he : switchRails (2*R) '' i.upper = i.swap.lower := by
    simpa only [Rails.swap_swap] using i.swap.switch_upper
  have hh := switchedTests D (2*R) ((i.open_upper.union (open_tails _ _)).union ho)
    (paired (i.open_upper.union (open_tails _ _)) ho
      (paired i.open_upper (open_tails _ _) (t.upper ⟨i,hg⟩).some t.cap.some
        ((t.data d.local_net).upper_cap ⟨i,hg⟩)) ct hu)
  rw [image_union,image_union,he,switch_tail_image] at hh
  exact hh

end UniqueCFT.Entropy.Pressure.Budget
end
