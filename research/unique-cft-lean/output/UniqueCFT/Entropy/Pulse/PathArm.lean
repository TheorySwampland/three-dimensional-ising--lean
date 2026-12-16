module

public import UniqueCFT.Entropy.Pulse.Run
public import UniqueCFT.Geometry.Pulse.Open

/-! Arms in the rest frame at a word boundary. The left path is read
backwards, so both outward parameters are nonnegative. Only the two
accumulated coordinates on the measured interval matter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord Set

def pathArm (R h τ k : ℝ) (right : Bool) (w : Path) : Set Point :=
  let v := if right then w else w.reverse
  arm R (duration h v) right (pathBend h τ k v) (pathDrift h τ k v)

variable {R L h τ k : ℝ}

theorem isOpen_pathArm (R h τ k : ℝ) (right : Bool) (w : Path) :
    IsOpen (pathArm R h τ k right w) := isOpen_interior

theorem pathArm_nil (R h τ k : ℝ) (right : Bool) : pathArm R h τ k right [] = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  simp only [pathArm, List.reverse_nil, ite_self, duration_nil] at hp
  have he := (show p ∈ rawArm R 0 right (pathBend h τ k []) (pathDrift h τ k [])
    from interior_subset hp)
  exact (lt_irrefl _) (he.1.2.1.trans (by simpa [pathBend] using he.2.1))

theorem arm_congr (R : ℝ) (right : Bool) {b c d e : ℝ → ℝ} (hL : 0 ≤ L)
    (he : ∀ a ∈ Icc 0 L, b a = d a ∧ c a = e a) :
    arm R L right b c = arm R L right d e := by
  apply congrArg interior
  have ha (z : ℝ × ℝ) (hz : z ∈ boundary R) :=
    he (z.2*L) ⟨mul_nonneg (boundary_fraction hz).1 hL,
      mul_le_of_le_one_left hL (boundary_fraction hz).2⟩
  ext p
  simp only [rawArm, mem_ofPred_eq, (he L (right_mem_Icc.mpr hL)).1]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact forall_congr' fun z => forall_congr' fun hz => by rw [(ha z hz).1, (ha z hz).2]

theorem pathArm_run (R k : ℝ) (right i : Bool) (m : ℕ)
    (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    pathArm R h τ k right (List.replicate m (.pulse i)) =
      pulseArm R (m*h) h τ (if i then k else -k) right := by
  simp only [pathArm, List.reverse_replicate, ite_self, duration_run]
  exact arm_congr _ _ (mul_nonneg (Nat.cast_nonneg _) hh.le)
    (fun _ ha => trajectory_run k m i hh hτ hτ' ha)

theorem pathArm_flats (R h τ k : ℝ) (right : Bool) (m : ℕ) :
    pathArm R h τ k right (Path.flats m) = arm R (4*m*h) right 0 0 := by
  obtain ⟨hd,hb,hc⟩ := trajectory_flats h τ k m
  have hr : (Path.flats m).reverse = Path.flats m := List.reverse_replicate
  simp only [pathArm, hr, ite_self, hd, hb, hc]

end UniqueCFT.Entropy.Pulse
end
