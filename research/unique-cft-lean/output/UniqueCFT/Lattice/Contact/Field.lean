module

public import UniqueCFT.Lattice.Contact.Cut
public import UniqueCFT.Lattice.Contact.Mirror
public import UniqueCFT.Lattice.Contact.Multiplier
import UniqueCFT.Lattice.Mirror.Cover.Condition
import IsingI.Barrier.GKS

/-! Local spin and difference bounds in arbitrary real exterior fields.
The exterior weight may test fixed boundary spins as well. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open IsingI BoxHit Harnack

universe u
variable {V : Type u} [Fintype V] {J : V → V → ℝ} {a : Site → V} {o : Site}
    {t : ℕ} {h : V → ℝ} {ν : CriticalState} {C : ℝ}

/-- Uniform estimate for a local spin difference paired with an exterior
function, valid in an arbitrary exterior field. -/
theorem mirror_exterior (ht : 0 < t) (hm : Mirror.SingleBoundary ν C t)
    (H : Intact J a o t) (hzero : ∀ y, latticeRadius (y - o) < t → h (a y) = 0)
    {G : (V → Bool) → ℝ} (hG : H.patch.Exterior G) (i : Fin 3) :
    |average J h (fun σ => G σ *
      (sgn (σ (a (o + Pi.single i 1))) - sgn (σ (a (o - Pi.single i 1)))))| ≤
      C * Real.sqrt (density ν t) / (t : ℝ) * average J h (fun σ => |G σ|) := by
  obtain ⟨N, hN, hp⟩ := single_pinned ht hm i
  have hfield (y : ↥(box t)) (hy : y ∉ shell t) : h (H.patch.vertex y) = 0 := by
    apply hzero
    rw [offset_radius]
    exact lt_of_le_of_ne (mem_box_iff_latticeRadius_le.mp y.property)
      (Ne.symm (mt (mem_shell y).mpr hy))
  rw [sub_eq_add_neg o]
  exact H.patch.average_exterior_le (boxPatch hN)
    (F := fun σ => sgn (σ (plusStep ht i)) - sgn (σ (minusStep ht i))) hfield hG hp

theorem mirror_mean (ht : 0 < t) (hm : Mirror.SingleBoundary ν C t)
    (H : Intact J a o t) (hzero : ∀ y, latticeRadius (y - o) < t → h (a y) = 0)
    (i : Fin 3) :
    |mean J h (a (o + Pi.single i 1)) - mean J h (a (o - Pi.single i 1))| ≤
      C * Real.sqrt (density ν t) / (t : ℝ) := by
  have he := mirror_exterior ht hm H hzero (G := fun _ => 1) (fun _ _ _ _ => rfl) i
  simpa only [one_mul, abs_one, average_const, mul_one, average_sub, mean] using he

/-- A single centered spin difference in every complete window. -/
theorem exists_mirror_mean (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] {J : V → V → ℝ}
      {a : Site → V} {o : Site} {t : ℕ} {h : V → ℝ}, 0 < t → Intact J a o t →
      (∀ y, latticeRadius (y - o) < t → h (a y) = 0) → ∀ i : Fin 3,
      |mean J h (a (o + Pi.single i 1)) - mean J h (a (o - Pi.single i 1))| ≤
        C * Real.sqrt (density ν t) / (t : ℝ) := by
  obtain ⟨C, hC, hm⟩ := Mirror.exists_single_boundary ν
  exact ⟨C, hC, fun ht H hzero i => mirror_mean ht (hm _ ht) H hzero i⟩

/-- The absolute one-arm bound survives every external ferromagnetic
network, even when the exterior field has arbitrary signs. -/
theorem exists_center_mean (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] {J : V → V → ℝ}
      {a : Site → V} {o : Site} {t : ℕ} {h : V → ℝ}, (∀ i j, 0 ≤ J i j) →
      0 < t → Intact J a o t → (∀ y, latticeRadius (y - o) < t → h (a y) = 0) →
      |mean J h (a o)| ≤ C * Real.sqrt (density ν t) := by
  obtain ⟨A, hA, harm⟩ := Wiring.exists_mean_bound ν
  refine ⟨3 * A, by positivity, ?_⟩
  intro V _ J a o t h hJ ht H hzero
  let T := translate o (box t)
  let i : ↥T := ⟨o, WireBound.center_mem o t⟩
  let g : V → ℝ := fun v => |h v|
  have ha := Barrier.abs_mean_le (K := J) (J := J) (g := h) (h := g)
    (fun x y => (abs_of_nonneg (hJ x y)).le) (fun _ => le_rfl) (a o)
  have hu := mean_le_cut H.embedding hJ (coupling_nonneg _) H.embedding_edge
    (show 0 ≤ g from fun _ => abs_nonneg _) i
  have h₁ : Wiring.Beyond i.val t (g ∘ H.embedding) := by
    intro j hj
    exact (congrArg abs (hzero j.val hj)).trans abs_zero
  have h₂ : Wiring.Beyond i.val t (exteriorField J H.embedding) :=
    fun j hj => H.exterior_zero j hj
  exact (ha.trans hu).trans ((add_le_add ((le_abs_self _).trans (harm T i t ht _ h₁))
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (harm T i t ht _ h₂))
      (by norm_num))).trans_eq (by ring))

end UniqueCFT.Contact
end
