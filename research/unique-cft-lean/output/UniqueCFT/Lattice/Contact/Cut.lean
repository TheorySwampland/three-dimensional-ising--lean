module

public import UniqueCFT.Lattice.Contact.Chart
public import UniqueCFT.Lattice.Wiring.Exterior
import IsingI.Wired.Restriction
import IsingI.Harnack.Scale

/-! The interior field and the entire exterior graph can be estimated
separately after cutting down to an intact lattice cube. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open IsingI Harnack BoxHit

variable {V W : Type*} [Fintype V] [Fintype W] {J : V → V → ℝ}
    {K : W → W → ℝ} {h : V → ℝ}

/-- Field induced by pinning all sites excluded by an embedding to plus. -/
def exteriorField (J : V → V → ℝ) (e : W ↪ V) (i : W) : ℝ :=
  ∑ x : V, if x ∈ Set.range e then 0 else J x (e i) + J (e i) x

/-- Exact interior couplings and an arbitrary exterior. The remaining
two source profiles live on the induced interior graph alone. -/
theorem mean_le_cut (e : W ↪ V) (hJ : ∀ i j, 0 ≤ J i j)
    (hK : ∀ i j, 0 ≤ K i j) (he : ∀ i j, J (e i) (e j) = K i j)
    (hh : 0 ≤ h) (i : W) :
    mean J h (e i) ≤ mean K (h ∘ e) i + 2 * mean K (exteriorField J e) i := by
  have hb : 0 ≤ exteriorField J e := by
    intro j
    exact Finset.sum_nonneg fun x _ =>
      ite_nonneg le_rfl (add_nonneg (hJ _ _) (hJ _ _))
  have hh' : 0 ≤ h ∘ e := fun j => hh (e j)
  refine le_trans ?_ (Wall.mean_add_le hK _ hb i)
  let f (x : V) (hx : x ∈ Set.range e) := Classical.choose hx
  have hf (x) (hx : x ∈ Set.range e) : e (f x hx) = x := Classical.choose_spec hx
  let hi : e i ∈ Set.range e := ⟨i, rfl⟩
  have hfi : f (e i) hi = i := e.injective (hf (e i) hi)
  have hpin := mean_le_of_pin_exterior hK (add_nonneg hh' hb) hJ hh
    (fun x => x ∈ Set.range e) f
    (fun x y hx hy hxy => (hf x hx).symm.trans ((congrArg e hxy).trans (hf y hy)))
    (fun x y hx hy => by rw [← he, hf, hf])
    (fun x hx => by simp only [Pi.add_apply, Function.comp_apply, exteriorField, hf, le_refl])
    (e i) hi
  rwa [hfi] at hpin

variable {a : Site → V} {o : Site} {R s d b : ℕ} {ν : CriticalState} {A C : ℝ}

theorem Intact.exterior_zero (H : Intact J a o R) (i : ↥(translate o (box R)))
    (hi : latticeRadius (i.val - o) < R) :
    exteriorField J H.embedding i = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  split
  · rfl
  · rename_i hx
    obtain ⟨h₁, h₂⟩ := H.disconnected _ hi _ (H.not_mem_embedding hx)
    exact (congrArg₂ (· + ·) h₂ h₁).trans (add_zero _)

omit [Fintype V] in
theorem Intact.field_on_box (H : Intact J a o R) (hs : s ≤ R)
    (hh : Supported a o s h) : Wiring.OnBox o s (h ∘ H.embedding) := by
  intro i hi
  apply hh
  intro j hj he
  have he' := H.inj j _ (hj.trans hs) (mem_cube.mp i.property) he
  exact hi.not_ge (he' ▸ hj)

/-- The first term comes from the single-leg comparison in the ordinary
cube. The second term is the entire contribution of exterior couplings. -/
theorem shell_mean_upper (hJ : ∀ i j, 0 ≤ J i j)
    (hA : 0 < A) (hleg : Wiring.Single ν b A)
    (harm : ∀ (T : Finset Site) (i : ↥T) (r : ℕ), 0 < r →
      ∀ g : ↥T → ℝ, Wiring.Beyond i.val r g →
      |mean (coupling (graph T)) g i| ≤ C * Real.sqrt (density ν r))
    (hs : 0 < s) (hsd : s ≤ d) (hb : b * s ≤ d) (hd : d < R)
    (H : Intact J a o R) (hh : 0 ≤ h) (hsrc : Supported a o s h)
    {y : Site} (hy : latticeRadius (y - o) = d) :
    mean J h (a y) ≤ A / Real.sqrt (density ν s) * (27 * density ν d) +
      2 * (C * Real.sqrt (density ν (R - d))) := by
  let T := translate o (box R)
  let i : ↥T := ⟨y, mem_cube.mpr (hy.le.trans hd.le)⟩
  have hi : latticeRadius (i.val - o) = d := hy
  have hleg' := hleg T o s hs (WireBound.cube_mono o (hb.trans hd.le)) _
    (fun j => hh (H.embedding j)) (H.field_on_box (hsd.trans hd.le) hsrc) i (hb.trans hi.ge)
  have hout : Wiring.Beyond i.val (R - d) (exteriorField J H.embedding) := by
    intro j hj
    apply H.exterior_zero
    have htri := radius_triangle j.val i.val o
    omega
  refine (mean_le_cut H.embedding hJ (coupling_nonneg _) H.embedding_edge hh i).trans
    (add_le_add (hleg'.trans ?_) (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (harm T i _ (by omega) _ hout)) (by norm_num)))
  exact mul_le_mul_of_nonneg_left (outside_upper ν T (hs.trans_le hsd) hi.ge) (by positivity)

end UniqueCFT.Contact
end
