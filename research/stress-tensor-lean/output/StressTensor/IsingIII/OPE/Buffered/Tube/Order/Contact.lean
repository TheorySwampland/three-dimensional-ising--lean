module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Edge
public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Basic

/-! Isolate one equal-time contact in a weakly ordered Wick configuration.
The real relative vector is held fixed as all other gaps are opened. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open Filter QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction
open scoped Topology

variable {n : ℕ}

private theorem spatial_contact {c : Point 2} (ht : c 0 = 0) (hc : c ≠ 0) :
    Minkowski.Spacelike c := by
  have h : ∃ j : Fin 2, c j.succ ≠ 0 := by
    by_contra! h
    apply hc
    funext k
    cases k using Fin.cases with
    | zero => exact ht
    | succ j => exact h j
  obtain ⟨j, hj⟩ := h
  rw [Minkowski.Spacelike, UniqueCFT.GNS.Spectrum.square_eq, ht,
    zero_pow (by decide : 2 ≠ 0), neg_zero, zero_add]
  exact (sq_pos_of_ne_zero hj).trans_le
    (Finset.single_le_sum (f := fun k : Fin 2 => (c k.succ)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

/-- Remove the later slot, open the other time gaps, and insert the later
slot again at the same real spacelike displacement. -/
theorem exists_contact {X : Config 2 (n+1)} (hp : ∀ j, 0 < X j 0)
    (hx : Function.Injective X) (hm : Monotone fun j => X j 0) (i : Fin n)
    (he : X i.castSucc 0 = X i.succ 0) {U : Set (Position (n+1))}
    (hU : U ∈ 𝓝 (wickRotate X)) :
    ∃ (z : Position n) (c : Point 2), z ∈ forwardTube 2 n ∧ Minkowski.Spacelike c ∧
      insertComplex true i z (SCV.realEmbed c) ∈ U := by
  let c : Point 2 := X i.succ - X i.castSucc
  have hc : Minkowski.Spacelike c := spatial_contact (sub_eq_zero.mpr he.symm)
    (sub_ne_zero.mpr (hx.ne i.castSucc_lt_succ.ne'))
  let Y : ℝ → Config 2 n := fun s j k =>
    X (i.succ.succAbove j) k + if k = 0 then s * (j.val : ℝ) else 0
  have ht (s : ℝ) (j : Fin n) : Y s j 0 = X (i.succ.succAbove j) 0 + s * (j.val : ℝ) := by
    simp [Y]
  have hY (s : ℝ) (hs : 0 < s) : wickRotate (Y s) ∈ forwardTube 2 n := by
    apply IsingI.wickRotate_mem_forwardTube
    intro j
    constructor
    · rw [ht]
      exact add_pos_of_pos_of_nonneg (hp _) (mul_nonneg hs.le (Nat.cast_nonneg _))
    intro k hjk
    rw [ht, ht]
    exact add_lt_add_of_le_of_lt (hm (Fin.strictMono_succAbove i.succ hjk).le)
      (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (Fin.lt_def.mp hjk)) hs)
  have hcont : Continuous (fun s => wickRotate (Y s)) := by
    refine continuous_pi fun j => continuous_pi fun k => ?_
    by_cases hk : k = 0
    · subst k
      simp [wickRotate, Y]
      fun_prop
    · simp only [wickRotate, Y, ite_eq_right hk]
      exact continuous_const
  have h0 : insertComplex true i (wickRotate (Y 0)) (SCV.realEmbed c) = wickRotate X := by
    unfold insertComplex
    refine Fin.insertNth_eq_iff.mpr ⟨?_, ?_⟩
    · funext k
      by_cases hk : k = 0 <;> simp [slot, wickRotate, Y, SCV.realEmbed, c, hk, he]
    · funext j k
      simp [slot, Fin.removeNth, wickRotate, Y]
  have hlim : Tendsto (fun s => insertComplex true i (wickRotate (Y s)) (SCV.realEmbed c))
      (𝓝[>] (0 : ℝ)) (𝓝 (wickRotate X)) := by
    have h : Continuous (fun s => insertComplex true i (wickRotate (Y s)) (SCV.realEmbed c)) :=
      (insertComplex_diff true i).continuous.comp
        (hcont.prodMk (continuous_const (y := SCV.realEmbed c)))
    simpa only [h0] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hu : ∀ᶠ s in 𝓝[>] (0 : ℝ), insertComplex true i (wickRotate (Y s)) (SCV.realEmbed c) ∈ U :=
    hlim.eventually hU
  obtain ⟨s, hs, hsu⟩ := (eventually_mem_nhdsWithin.and hu).exists
  exact ⟨wickRotate (Y s), c, hY s hs, hc, hsu⟩

#check @exists_contact
#print axioms exists_contact

end StressTensor.IsingIII.OPE.Buffered.Tube
