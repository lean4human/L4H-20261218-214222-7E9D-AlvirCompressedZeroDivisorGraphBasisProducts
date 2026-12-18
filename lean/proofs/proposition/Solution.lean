import Mathlib
import Target

open UniqueFactorizationMonoid

theorem Alvir.select_basis_factors {D : Type*} [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] {ι : Type*} {I : Ideal D} {n : ι → D} {B : Set D}
    (hB : Alvir.IsBasis I n B) (fs : List D)
    (hfs : ∀ p ∈ fs, Irreducible p ∧ p ∉ I) :
    ∃ ds : List D, (∀ d ∈ ds, d ∈ B) ∧ ∀ i t, n i ∣ fs.prod * t ↔ n i ∣ ds.prod * t := by
  classical
  induction fs with
  | nil => exact ⟨[], by simp⟩
  | cons p rest ih =>
    obtain ⟨hp,hpI⟩ := hfs p List.mem_cons_self
    obtain ⟨ds,hds,heq⟩ := ih (fun q hq => hfs q (List.mem_cons_of_mem _ hq))
    by_cases h : ∃ i, p ∣ n i
    · obtain ⟨d,hd,hpd⟩ := hB.2.1 p hpI h
      refine ⟨d::ds, ?_, ?_⟩
      · intro e he
        rw [List.mem_cons] at he
        exact he.elim (fun h => h ▸ hd) (hds e)
      · intro i t
        simp only [List.prod_cons]
        calc
          n i ∣ p * rest.prod * t ↔ n i ∣ rest.prod * (p*t) := by ac_nf
          _ ↔ n i ∣ ds.prod * (p*t) := heq i (p*t)
          _ ↔ n i ∣ ds.prod * (d*t) := ((hpd.mul_right t).mul_left ds.prod).dvd_iff_dvd_right
          _ ↔ n i ∣ d * ds.prod * t := by ac_nf
    · refine ⟨ds,hds,?_⟩
      intro i t
      have hrel := (hp.isRelPrime_iff_not_dvd.mpr (fun hd => h ⟨i,hd⟩)).symm
      rw [List.prod_cons, mul_assoc, ← heq]
      constructor
      · exact hrel.dvd_of_dvd_mul_left
      · intro hn
        exact hn.trans (dvd_mul_left _ _)

theorem Alvir.basis_product_annihilator {D : Type*} [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] {ι : Type*} {I : Ideal D} {n : ι → D} {B : Set D}
    (hcover : ∀ a, a ∈ I ↔ ∃ i, n i ∣ a) (hB : Alvir.IsBasis I n B)
    {a : D} (ha : a ∉ I) :
    ∃ ds : List D, (∀ d ∈ ds, d ∈ B) ∧ Alvir.SameAnnihilator I a ds.prod := by
  classical
  let : StrongNormalizationMonoid D := UniqueFactorizationMonoid.strongNormalizationMonoid
  have ha0 : a ≠ 0 := fun h => ha (h ▸ I.zero_mem)
  let fs := (normalizedFactors a).toList
  have hassoc : Associated fs.prod a := by
    change Associated (normalizedFactors a).toList.prod a
    rw [Multiset.prod_toList]
    exact prod_normalizedFactors ha0
  have hfs : ∀ p ∈ fs, Irreducible p ∧ p ∉ I := by
    intro p hp
    have hp' : p ∈ normalizedFactors a := by simpa [fs] using hp
    have hprime := prime_of_normalized_factor p hp'
    refine ⟨hprime.irreducible, fun hi => ha ?_⟩
    have hd : p ∣ a := (Multiset.dvd_prod hp').trans (prod_normalizedFactors ha0).dvd
    obtain ⟨c, rfl⟩ := hd
    exact I.mul_mem_right c hi
  obtain ⟨ds,hds,hdiv⟩ := Alvir.select_basis_factors hB fs hfs
  refine ⟨ds,hds,?_⟩
  intro t
  rw [hcover (a*t), hcover (ds.prod*t)]
  exact exists_congr (fun i => (hassoc.mul_right t).dvd_iff_dvd_right.symm.trans (hdiv i t))

theorem Alvir.vertex_of_same {D : Type*} [CommRing D] {I : Ideal D} {a b : D}
    (h : Alvir.SameAnnihilator I a b) (ha : Alvir.IsVertex I a) : Alvir.IsVertex I b := by
  refine ⟨?_,?_⟩
  · intro hb
    exact ha.1 (by simpa only [mul_one] using (h 1).mpr (by simpa using hb))
  · obtain ⟨t,ht,hat⟩ := ha.2
    exact ⟨t, ht, (h t).mp hat⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro D _ _ _ I ι n B _ hcover _ hB
  constructor
  · intro a
    constructor
    · intro ha
      obtain ⟨ds,hds,h⟩ := Alvir.basis_product_annihilator hcover hB ha.1
      exact ⟨ds,hds,Alvir.vertex_of_same h ha,h⟩
    · rintro ⟨ds,_,hb,h⟩
      exact Alvir.vertex_of_same (fun t => (h t).symm) hb
  · intro ds bs _ _ _ _ _
    exact hcover _
