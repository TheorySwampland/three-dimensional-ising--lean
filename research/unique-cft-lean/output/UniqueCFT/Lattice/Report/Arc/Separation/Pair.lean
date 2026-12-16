module

public import UniqueCFT.Lattice.Report.Arc.Separation.Compare
public import UniqueCFT.Lattice.Report.Arc.Spatial

/-! The connected two-point reading decays faster than every inverse
power in each scalar row and each spatial gauge. The fine displacement
need not be a multiple of the block size. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D Null Radial Posterior
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

variable {ι : Type*} {s : Scale ι} {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] {B : Null.Base A} {n : ℕ} {w : Weight} {a : Y}
    {q : A ⊗[ℝ] Space Y} {T : Reading B n Y} {r : ι → ℕ}
    {u v : ι → Site}

omit [Fintype Y] [FiniteDimensional ℝ A] in
theorem far_trim (a : Y) {l : ι → ℕ} (hl : near s l)
    (hv : Short s (fun i => latticeRadius (v i))) (g : Local A Y) :
    s.Rows (fun i => shiftA A Y (v i) g -
      shield (l i) (shiftA A Y (v i) (truncate a (l i) g))) := by
  have h₁ := (trim_error a hl g).translate hv
  simp only [map_sub] at h₁
  have h₂ := shield_error ((truncated_rows s a l g).translate hv) hl
  exact (h₁.add h₂).congr fun _ => sub_add_sub_cancel _ _ _

theorem two (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hs : near s r) (hr : Short s r) (hu : Short s (fun i => latticeRadius (u i)))
    (hv : Short s (fun i => latticeRadius (v i)))
    (hd : ∀ i, r i ≤ latticeRadius (v i - n • u i)) (f g : Local A Y) :
    s.Rows (fun i => residual (reverse w a q T) n (u i) f (shiftA A Y (v i) g)) := by
  let l := fun i => width n (delay h) (r i)
  let m := fun i => latticeRadius (n • u i) + latticeRadius (v i) + l i
  have hl : Short s l := hr.width n _
  have hm : Short s m := ((hu.scale n).add hv).add hl
  have hn : near s l := hs.width n _
  refine compare (u := u) (m := m) h hc ho hn hl hm hu
    (fun i => Nat.add_le_add_right (Nat.le_add_right _ _) _) ?_ ?_
    ((s.const_rows g).translate hv) (far_trim a hn hv g) f
  · intro i
    exact ((truncate_reads a (l i) g).translate (v i)
      (Nat.add_le_add_right (Nat.le_add_left _ _) _)).shield _
  intro i
  exact shield_outside (truncate_reads a (l i) g) _ _ (hd i)

omit [Fintype Y] in
theorem shift_zero (f : Local A Y) : shiftA A Y 0 f = f := by
  refine eval_ext fun x => ?_
  rw [shiftA_eval]
  exact congrArg (fun y => eval y f) (funext fun i => congrArg x (zero_add i))

theorem pair_at (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hs : near s r) (hr : Short s r) (hv : Short s (fun i => latticeRadius (v i)))
    (hd : ∀ i, r i ≤ latticeRadius (v i)) (f g : Local A Y) :
    s.Rows (fun i => limitPair (reverse w a q T) f (shiftA A Y (v i) g)) := by
  have ht := two h hc ho hs hr (u := fun _ => 0) (Short.const s _) hv
    (fun i => by rw [smul_zero,sub_zero]; exact hd i) f g
  simpa only [residual,limitPair,smul_zero,shift_zero] using ht

theorem spatial_short : Short spatial (fun i => latticeRadius i) := by
  refine (spatial.power 1).le fun i => ?_
  rw [Nat.abs_cast,pow_one]
  exact le_add_of_nonneg_left zero_le_one

theorem spatial_near : near spatial (fun i => latticeRadius i) :=
  ⟨1,zero_le_one,fun i => by rw [one_mul]; exact le_rfl⟩

theorem pair (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (J V : Local A Y) :
    spatial.Rows (fun i => limitPair (reverse w a q T) J (shiftA A Y i V)) :=
  pair_at h hc ho spatial_near spatial_short (v := id) spatial_short (fun _ => le_rfl) J V

theorem spatial_bound {f : Site → ℝ} (hf : spatial.Bound f) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (1+(latticeRadius i:ℝ))^N * f i ≤ C := by
  obtain ⟨Q,hQ⟩ := hf
  obtain ⟨C,hC,hc⟩ := hQ (N+Q)
  refine ⟨C,hC,fun i => ?_⟩
  have hm := hc i
  change (1+(latticeRadius i:ℝ))^(N+Q) * |f i| ≤ C * (1+(latticeRadius i:ℝ))^Q at hm
  rw [pow_add,mul_right_comm] at hm
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
    (le_of_mul_le_mul_right hm (by positivity))

theorem pair_shift (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (J V : Local A Y) (l : A →ₗ[ℝ] ℝ) (p N : ℕ) :
    let R := reverse w a q T
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Site, (1+(latticeRadius z:ℝ))^N *
      Null.gauge p (coefficient l (R (prod A Y J (shiftA A Y (n • z) V)) -
        prod A Y (R J) (shiftA A Y z (R V)))) ≤ C := by
  have hn : 0 < n := ho.pos
  have ht := pair_at h hc ho spatial_near spatial_short (v := fun z => n • z)
    (spatial_short.scale n) (fun z => by rw [Seam.radius_mul]; exact Nat.le_mul_of_pos_left _ hn)
    J V
  simpa only [limitPair,←h.shift hc ho] using spatial_bound (ht l p) N

end UniqueCFT.Report.Arc.Separation
end
