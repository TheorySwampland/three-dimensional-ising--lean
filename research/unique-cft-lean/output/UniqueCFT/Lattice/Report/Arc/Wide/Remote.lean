module

public import UniqueCFT.Lattice.Report.Arc.Wide.Gap

/-! Uniform sensitivity to the central report of a bounded multiplier
measurable outside the inner fine box. All polynomial losses in the
large box are independent of the requested inner decay exponent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Radial
open scoped Classical TensorProduct

variable {I Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n : ℕ} {w : Weight} {a : Y}
    {q : A ⊗[ℝ] Space Y} {T : Reading B n Y}

private structure RemoteTest (n : ℕ) (Y : Type) where
  j : ℕ
  m : ℕ
  inner : m ≤ j
  f : (Site → Y) → ℝ
  norm : ∀ y, |f y| ≤ 1
  depends : ∀ y z, (∀ i, i ∉ box (Posterior.size n m) → y i = z i) → f y = f z

private theorem constant_bound (j : I → ℕ) {g : I → ℝ} (hg : ∀ t, |g t| ≤ 1) :
    Small j (fun _ => 0) (fun t => algebraMap ℝ A (g t)) := by
  intro l
  refine ⟨0,fun p => ⟨|l 1|,abs_nonneg _,fun t => ?_⟩⟩
  dsimp only
  rw [Algebra.algebraMap_eq_smul_one,map_smul,smul_eq_mul,abs_mul,Nat.cast_zero,add_zero,
    one_pow,one_mul,pow_zero,mul_one]
  exact mul_le_of_le_one_left (abs_nonneg _) (hg t)

variable [FiniteDimensional ℝ A]

private theorem remote_small (h : Posterior.Solved w a q T)
    (hc : Resampling.Compatible w a q) (ho : Odd n) (x e : Site → Y) :
    Small (RemoteTest.j (n := n) (Y := Y)) RemoteTest.m (fun s =>
      expect w a q T s.j x e (fun y => algebraMap ℝ A (s.f y)) -
      expect w a q T s.j (Function.update x 0 a) e (fun y => algebraMap ℝ A (s.f y))) := by
  let J : RemoteTest n Y → ℕ := RemoteTest.j
  let M : RemoteTest n Y → ℕ := RemoteTest.m
  let J' := fun z : RemoteTest n Y × (Site → Y) => J z.1
  let M' := fun z : RemoteTest n Y × (Site → Y) => M z.1
  let F := fun (s : RemoteTest n Y) (y : Site → Y) => algebraMap ℝ A (s.f y)
  let d := fun s => drift w a q T x e (M s)
  have hf : Small J' (fun _ => 0) (fun z => F z.1 z.2) :=
    constant_bound J' (g := fun z => z.1.f z.2) (fun z => z.1.norm z.2)
  have hd : Small J' M' (fun z => d z.1 z.2) := drift_small h x e J' M' Prod.snd
  let R := fun t (s : RemoteTest n Y) => expect w a q T (J s) t e
  have hd' : Small J M (fun s => R x s (d s)) := small_mean w a q T x e hd
  have hf' : Small J (fun _ => 0) (fun s => R x s (F s)) := small_mean w a q T x e hf
  have hdf : Small J M (fun s => R x s (fun y => d s y * F s y)) :=
    small_mean w a q T x e (hd.mul hf)
  have hr : Small J (fun _ => 0) (fun s =>
      R (Function.update x 0 a) s (Posterior.odds T 0 a (x 0))) :=
    small_mean w a q T _ e (odds_small T a (x 0) J' Prod.snd)
  have he (s : RemoteTest n Y) :
      R x s (F s) - R (Function.update x 0 a) s (F s) =
        (R x s (d s) * R x s (F s) - R x s (fun y => d s y * F s y)) *
          R (Function.update x 0 a) s (Posterior.odds T 0 a (x 0)) :=
    remote_gap hc ho s.inner x e _ (fun y z hh => congrArg (algebraMap ℝ A) (s.depends y z hh))
  change Small J M (fun s => R x s (F s) - R (Function.update x 0 a) s (F s))
  simp only [he]
  exact ((hd'.mul hf').sub hdf).mul hr

theorem remote (h : Posterior.Solved w a q T) (hc : Resampling.Compatible w a q)
    (ho : Odd n) (l : A →ₗ[ℝ] ℝ) (x e : Site → Y) :
    ∃ d : ℕ, ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j m : ℕ, m ≤ j →
      ∀ f : (Site → Y) → ℝ, (∀ y, |f y| ≤ 1) →
      (∀ y z, (∀ i, i ∉ box (Posterior.size n m) → y i = z i) → f y = f z) →
      (1+(m:ℝ))^p * |row w a q T l j x e f -
        row w a q T l j (Function.update x 0 a) e f| ≤ C*(1+(j:ℝ))^d := by
  obtain ⟨d,hd⟩ := remote_small h hc ho x e l
  refine ⟨d,fun p => ?_⟩
  obtain ⟨C,hC,hc'⟩ := hd p
  refine ⟨C,hC,fun j m hm f hf hg => ?_⟩
  rw [row_expect,row_expect,←map_sub]
  exact hc' ⟨j,m,hm,f,hf,hg⟩

end UniqueCFT.Report.Arc.Wide
end
