module

public import UniqueCFT.Lattice.Report.Spatial.LayerBracket
public import UniqueCFT.Lattice.Report.Spatial.Relabel
public import UniqueCFT.Lattice.Report.Spatial.Sensor
public import UniqueCFT.Lattice.Report.Insertion.Linearity

/-! Uniform averaging over the actual group of rotations of the
record. Each layer retains its radius, size bound and spin parity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.MenuAction

open QFTModel.Ising3D Projection Radial Null
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {G : Type} [Group G] [Fintype G] {D : Action G} (q : MenuAction D P.menu)
    {m : ℕ} {C : ℝ} {f : (Site → P.menu.A) → ℝ}

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

def meanLayer (f : (Site → P.menu.A) → ℝ) :=
  Action.coin G • ∑ g : G, f ∘ (D.relabel q.act g).table

theorem meanLayer_apply (x : Site → P.menu.A) :
    q.meanLayer f x = ∑ g : G, Action.coin G * f ((D.relabel q.act g).table x) := by
  rw [meanLayer,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.mul_sum]
  rfl

theorem meanLayer_bound (h : ∀ x, |f x| ≤ C) (x : Site → P.menu.A) :
    |q.meanLayer f x| ≤ C := by
  rw [q.meanLayer_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans_eq
    (Action.coin_sum G C))
  intro g _
  rw [abs_mul,abs_of_pos (Action.coin_pos G)]
  exact mul_le_mul_of_nonneg_left (h _) (Action.coin_pos G).le

theorem meanLayer_reads (h : Reads (box m) f) : Reads (box m) (q.meanLayer f) := by
  intro x y hy
  rw [q.meanLayer_apply,q.meanLayer_apply]
  exact Finset.sum_congr rfl fun g _ => congrArg (Action.coin G * ·)
    (h _ _ ((D.relabel q.act g).table_box _ x y hy))

theorem meanLayer_even (h : ∀ x, f (P.menu.flip ∘ x) = f x) (x : Site → P.menu.A) :
    q.meanLayer f (P.menu.flip ∘ x) = q.meanLayer f x := by
  rw [q.meanLayer_apply,q.meanLayer_apply]
  refine Finset.sum_congr rfl fun g _ => congrArg (Action.coin G * ·) ?_
  have he : (D.relabel q.act g).table (P.menu.flip ∘ x) =
      P.menu.flip ∘ (D.relabel q.act g).table x :=
    funext fun _ => q.flip g _
  rw [he,h]

theorem meanLayer_fixed (g : G) (x : Site → P.menu.A) :
    q.meanLayer f ((D.relabel q.act g).table x) = q.meanLayer f x := by
  rw [q.meanLayer_apply,q.meanLayer_apply]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun b => ?_
  change Action.coin G * f (D.transport q.act b (D.transport q.act g x)) =
    Action.coin G * f (D.transport q.act (b*g) x)
  rw [D.transport_mul]

def meanPull (w : Weight) (a : P.menu.A) : Space P.menu.A →L[ℝ] Space P.menu.A :=
  Action.coin G • ∑ g : G, (D.relabel q.act g).pull w a

theorem meanPull_apply (w : Weight) (a : P.menu.A) (v : Space P.menu.A) :
    q.meanPull w a v =
      Action.coin G • ∑ g : G, (D.relabel q.act g).pull w a v := by
  rw [meanPull,smul_apply,sum_apply]

theorem meanPull_fixed (w : Weight) (a : P.menu.A) (v : Space P.menu.A)
    (h : ∀ g, (D.relabel q.act g).pull w a v = v) : q.meanPull w a v = v := by
  rw [q.meanPull_apply]
  have hh : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  simp only [h,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,Action.coin,inv_mul_cancel₀ hh,
    one_smul]

theorem meanLayer_bracket (w : Weight) (a : P.menu.A) (hr : Reads (box m) f)
    (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) :
    bracket w a (q.meanLayer f) = q.meanPull w a (bracket w a f) := by
  have hd := hr.cube_decay hC hb w
  obtain ⟨⟨_,hs⟩,he⟩ := bracket_sum a hd.pos hd.lt w.cube_decay
    (fun g => f ∘ (D.relabel q.act g).table)
    (fun g => ⟨_,(D.relabel q.act g).table_decay hd⟩) Finset.univ
  rw [meanLayer,hs.bracket_smul w.cube_decay,he,q.meanPull_apply]
  exact congrArg (Action.coin G • ·) (Finset.sum_congr rfl fun g _ =>
    ((D.relabel q.act g).pull_bracket w a hd w.cube_decay).symm)

end UniqueCFT.Report.Spatial.MenuAction
end
