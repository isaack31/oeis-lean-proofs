# Scope of the literature check for the second permanent

Checked 13 December 2026. The target is the largest **distinct** value below the maximum over every assignment of the integers 1 through $n+1$, including assignments with the largest possible subdiagonal.

| Source | What it establishes |
|---|---|
| [OEIS A403328](https://oeis.org/A403328), [A403267](https://oeis.org/A403267) and [A403329](https://oeis.org/A403329) | The maximum, a specific assignment and the minimum. |
| [Fatih Sik's programs and tables](https://github.com/FatihSik/oeis/tree/main/A403325-hessenberg-toeplitz) | Extremal values for determinants and permanents. |
| [M. McBratney, v1.4](https://zenodo.org/records/25110793), Lemma 6, Theorem 1 and Table 2 | Sorting at fixed subdiagonal and comparison of the best values across subdiagonals. In particular the order-seven loss of 7,518 was already tabulated. |
| [E. Bunel Horriere, v2](https://zenodo.org/records/25107722), Theorems 4 and 5 and the discussion of limitations | Uniqueness and a sharp bound for smaller subdiagonals. The unrestricted second rank requires a quantitative comparison within the largest subdiagonal. |

The [supplement](../../article/second.pdf) supplies this last comparison in Lemma 2 and applies it in Theorem 1. The revision retains the term $(n+1)^{n-3}$ in the weight estimate as a lower bound for the separation below the second score. It uses McBratney's fixed-subdiagonal comparison (Lemma 6) for the decreasing rows, with a proof of strictness by prefix sums. The auxiliary rows for $b=n$ need not be admissible.

Searches included the identifiers A403328 and A403267, the authors' names, “Hessenberg–Toeplitz” with “second largest permanent”, “second best” and “runner-up”, and the consecutive values 46306233 and 1907366257. The follow-up check also used “third largest”, “gap” and “subdiagonal” and revisited Zenodo, DataCite and GitHub. Sources included OEIS and its history, Zenodo, DataCite, arXiv, zbMATH, HAL, OpenAlex and GitHub repositories and commits. No earlier general solution was located in the sources checked. GitHub code search, some large repository trees, OEIS numeric searches and citation indexes had incomplete coverage or access restrictions. This check does not establish priority.
