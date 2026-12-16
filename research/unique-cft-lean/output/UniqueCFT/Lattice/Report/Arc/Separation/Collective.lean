module

public import UniqueCFT.Lattice.Report.Arc.Separation.Bundle

/-! Separate one mark from all remaining marks at once. The number of
marks is fixed, but each center and every admissible separation can vary.
The price of each additional factor is a fixed power of the diameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D Null Radial Posterior
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

variable {ι τ : Type*} {s : Scale ι} {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] {B : Null.Base A} {n : ℕ} {w : Weight} {a : Y}
    {q : A ⊗[ℝ] Space Y} {T : Reading B n Y} {r L : ι → ℕ}
    {u : ι → Site} {z : ι → τ → Site}

def marks (t : Finset τ) (J : τ → Local A Y) (x : τ → Site) :=
  bundle t (fun i => shiftA A Y (x i) (J i))

omit [Fintype Y] in
theorem marks_rows (t : Finset τ) (J : τ → Local A Y) (hL : Short s L)
    (hz : ∀ i ∈ t, ∀ k, latticeRadius (z k i) ≤ L k) :
    s.coarse.Rows (fun k => marks t J (z k)) :=
  bundle_rows t fun i hi => (s.const_rows (J i)).translate (hL.mono (hz i hi))

theorem detach (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q)
    (ho : Odd n) (t : Finset τ) (J : τ → Local A Y) (f : Local A Y)
    (hs : near s r) (hr : Short s r) (hL : Short s L)
    (hu : ∀ k, latticeRadius (n • u k) ≤ L k)
    (hz : ∀ i ∈ t, ∀ k, latticeRadius (z k i) ≤ L k)
    (hd : ∀ i ∈ t, ∀ k, r k ≤ latticeRadius (z k i - n • u k)) :
    s.Rows (fun k => residual (reverse w a q T) n (u k) f (marks t J (z k))) := by
  let l := fun i => width n (delay h) (r i)
  let m := fun i => L i + l i
  let G := fun k i => shiftA A Y (z k i) (J i)
  let H := fun k i => shield (l k) (shiftA A Y (z k i) (truncate a (l k) (J i)))
  have hl : Short s l := hr.width n _
  have hn : near s l := hs.width n _
  have hp : Short s (fun k => latticeRadius (u k)) := hL.mono fun k => by
    have hh := hu k
    rw [Seam.radius_mul] at hh
    exact (Nat.le_mul_of_pos_left _ ho.pos).trans hh
  have hG (i) (hi : i ∈ t) : s.coarse.Rows (fun k => G k i) :=
    (s.const_rows (J i)).translate (hL.mono (hz i hi))
  have hH (i) (hi : i ∈ t) : s.Rows (fun k => G k i - H k i) :=
    far_trim a hn (hL.mono (hz i hi)) (J i)
  refine compare (u := u) (m := m) h hc ho hn hl (hL.add hl) hp
    (fun k => Nat.add_le_add_right (hu k) _) ?_ ?_
    (bundle_rows t (f := G) hG) (bundle_error t (f := G) (g := H) hG hH) f
  · exact fun k => ReadsBox.bundle t fun i hi =>
      ((truncate_reads a (l k) (J i)).translate (z k i)
        (Nat.add_le_add_right (hz i hi k) _)).shield _
  exact fun k => Outside.bundle t fun i hi =>
    shield_outside (truncate_reads a (l k) (J i)) _ _ (hd i hi k)

omit [Fintype Y] in
theorem marks_insert [DecidableEq τ] {i : τ} {t : Finset τ} (hi : i ∉ t)
    (J : τ → Local A Y) (x : τ → Site) :
    marks (insert i t) J x = prod A Y (shiftA A Y (x i) (J i)) (marks t J x) :=
  bundle_insert hi _

theorem collective (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q)
    (ho : Odd n) (t : Finset τ) (J : τ → Local A Y)
    (hs : near s r) (hr : Short s r) (hL : Short s L)
    (hz : ∀ i ∈ t, ∀ k, latticeRadius (z k i) ≤ L k)
    (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∀ k, r k ≤ latticeRadius (z k i - z k j)) :
    let R := reverse w a q T
    s.Rows (fun k => R (marks t J (fun i => n • z k i)) -
      marks t (fun i => R (J i)) (z k)) := by
  intro R
  induction t using Finset.induction with
  | empty =>
    simp only [marks,bundle_empty,R,h.reverse_unit,sub_self]
    exact Scale.Rows.zero _
  | @insert i t hi ih =>
    have h₁ := hz i (Finset.mem_insert_self _ _)
    have h₂ := fun j (hj : j ∈ t) => hz j (Finset.mem_insert_of_mem hj)
    have h₃ := ih h₂ (fun j hj k hk =>
      hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    have hu : s.coarse.Rows (fun k => shiftA A Y (z k i) (R (J i))) :=
      (s.const_rows _).translate (hL.mono h₁)
    have ht := detach (u := fun k => z k i) (z := fun k j => n • z k j)
      h hc ho t J (J i) hs hr (hL.mul n)
      (fun k => by rw [Seam.radius_mul]; exact Nat.mul_le_mul_left n (h₁ k))
      (fun j hj k => by rw [Seam.radius_mul]; exact Nat.mul_le_mul_left n (h₂ j hj k))
      (fun j hj k => by
        have hji : j ≠ i := fun he => hi (he ▸ hj)
        rw [←smul_sub,Seam.radius_mul]
        exact (hd j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _) hji k).trans
          (Nat.le_mul_of_pos_left _ ho.pos))
    refine (ht.add (h₃.left hu)).congr fun k => ?_
    simp only [marks_insert hi,residual,map_sub,sub_add_sub_cancel,R]

end UniqueCFT.Report.Arc.Separation
end
