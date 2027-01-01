"""Offline controls for public-only version selection and scoped page replacement."""
from hashlib import sha256
import json
import re
import sys
import unittest
from copy import deepcopy
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "skills/project-lemma-publication/scripts"))
import paper_pages as papers
import public_pages as pages
from catalogue_check import Page


class LandingPagesTest(unittest.TestCase):
    def test_inline_dimensions_and_greek_letters(self):
        sample = (r"\begin{abstract}For \(k\times n\), \(2\le k\le\alpha n\) "
                  r"and \(0<\alpha<6/\pi^2\). Fix \(\alpha\) and vary \(k\).\end{abstract}")
        self.assertEqual(papers.abstract_text(sample), [
            "For k×n, 2 ≤ k ≤ αn and 0<α<6/π². Fix α and vary k."
        ])
        self.assertEqual(papers.abstract_text(
            r"\begin{abstract}With \(\alpha\) a constant, take \(\pi x\).\end{abstract}"
        ), ["With α a constant, take πx."])
        for prefix in (r"\alpha", r"\pi", r"\times"):
            with self.subTest(prefix=prefix), self.assertRaisesRegex(ValueError, "Unsupported TeX"):
                papers.abstract_text(sample.replace(prefix, prefix + "x"))

    def test_two_homomorphisms(self):
        sample = (r"\begin{abstract}Let \(A:H\to G\), \(G=\prod_j\Z/p^{a_j}\Z\). "
                  r"If \(\ker(pB)\subseteq\ker A\), take "
                  r"\mbox{\(1+2\sum_j(p^{a_j}-1)\)}.\end{abstract}")
        self.assertEqual(papers.abstract_text(sample), [
            "Let A:H → G, G=∏ⱼ ℤ/p^(aⱼ)ℤ. If ker(pB) ⊆ ker A, take 1+2∑ⱼ(p^(aⱼ)-1)."
        ])
        for command in (r"\ker", r"\to", r"\sum", r"\prod", r"\mbox"):
            with self.subTest(command=command), self.assertRaisesRegex(ValueError, "Unsupported TeX"):
                papers.abstract_text(sample.replace(command, command + "x"))

    def test_steiner_deficit(self):
        formula = r"m\binom{k}{t}"
        source = r"\begin{abstract}Exactly \(m\binom{k}{t}\) sets.\end{abstract}"
        self.assertEqual(papers.abstract_text(source), ["Exactly m · C(k,t) sets."])
        for damage in (r"m\binomx{k}{t}", r"m\binom{k}{s}"):
            with self.subTest(damage=damage), self.assertRaisesRegex(ValueError, "Unsupported TeX"):
                papers.abstract_text(source.replace(formula, damage))
        for p, q in (("047", "049"), ("049", "047")):
            self.assertIn(q, [other for other, _ in papers.READ_NEXT[p]])

    def test_selecting_rotations(self):
        sample = (r"\begin{abstract}Take \(3h\,2^{c-1}\) shifts "
                  r"with \(a\ge0,\ h\ge1\).\end{abstract}")
        self.assertEqual(papers.abstract_text(sample),
                         ["Take 3h · 2^(c−1) shifts with a ≥ 0, h ≥ 1."])
        for bad in (r"\thinspace", r"\unknown"):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "Unsupported TeX"):
                papers.abstract_text(sample.replace(r"\,", bad))

    def test_cyclic_rotations(self):
        sample = (r"\begin{abstract}At length \(3\cdot 2^a\), take "
                  r"\(\min(2^a,3)\).\end{abstract}")
        self.assertEqual(papers.abstract_text(sample), ["At length 3 · 2^a, take min(2^a,3)."])
        for command in (r"\min", r"\cdot"):
            with self.subTest(command=command), self.assertRaisesRegex(ValueError, "Unsupported TeX"):
                papers.abstract_text(sample.replace(command, command + "x"))

    def test_traceability_maximum(self):
        sample = (r"\begin{abstract}For \(q\ge 2\), take "
                  r"\(\max\{q,q-1+\lfloor(q-1)/t\rfloor\}\).\end{abstract}")
        self.assertEqual(papers.abstract_text(sample), ["For q ≥ 2, take max{q,q-1+⌊(q-1)/t⌋}."])
        with self.assertRaisesRegex(ValueError, "Unsupported TeX"):
            papers.abstract_text(sample.replace(r"\max", r"\maxima"))

    def test_freiman_bounds(self):
        sample = (r"\begin{abstract}In \(\mathbb Z^r\), take \([0,2^{\ell_i}]\) "
                  r"with \(\sum_i\ell_i\le n-r-1\).\end{abstract}")
        self.assertEqual(papers.abstract_text(sample), ["In ℤʳ, take [0,2^(ℓᵢ)] with ∑ᵢ ℓᵢ ≤ n-r-1."])
        with self.assertRaisesRegex(ValueError, "Unsupported TeX"):
            papers.abstract_text(sample.replace(r"\ell_i", r"\ell_j"))

    def test_dataset_rights_in_rendered_json(self):
        def parse(item):
            data = json.dumps({"@graph": [{"subjectOf": [item]}]})
            Page(papers.SITE, f'<script type="application/ld+json">{data}</script>'.encode())

        good = {"@type": ["Dataset"], "creator": {"@type": "Person", "name": "Example"},
                "license": "https://creativecommons.org/licenses/by/4.0/"}
        parse(good)
        parse({"@type": "WebPage"})
        for key in ("creator", "license"):
            with self.assertRaisesRegex(ValueError, key):
                parse({k: v for k, v in good.items() if k != key})
        for bad in ({"creator": {"@type": "Person", "name": " "}}, {"license": "CC BY"}):
            with self.assertRaises(ValueError):
                parse({**good, **bad})

    def test_reading_notes_are_tied_to_exact_releases(self):
        root = Path(__file__).resolve().parents[2]
        for tag, (filename, label) in papers.READING_NOTES.items():
            with self.subTest(tag=tag):
                note = (root / "reading" / filename).read_text(encoding="utf-8")
                self.assertIn(f"/releases/download/{tag}/{tag}.pdf#page=", note)
                self.assertIn("OpenAI Codex", note)
                link = papers.reading_note(tag)
                self.assertIn(f"/blob/main/reading/{filename}", link)
                self.assertIn(label, link)
                self.assertEqual(papers.reading_note(tag + "-revised"), "")

    def test_discussions_match_paper_and_posted_edition(self):
        root = Path(__file__).resolve().parents[2]
        readme = (root / "README.md").read_text(encoding="utf-8")
        for paper, post, version in (("016", "07", "1.0.2"), ("024", "26", "1.0.3"),
                                     ("026", "09", "1.0.3"), ("030", "24", "1.0.0"),
                                     ("031", "27", "1.0.0")):
            with self.subTest(paper=paper):
                url = f"https://askully.org/posts/ASK-2612.000{post}/"
                self.assertIn(f"[{paper}]({url}) (v{version})", readme)
                self.assertEqual(readme.count(url), 1)
                html = (root / "docs/papers" / paper / "index.html").read_text(encoding="utf-8")
                self.assertEqual(html.count(f'href="{url}"'), 1)
                article = json.loads(html.split('<script type="application/ld+json">')[1].split('</script>')[0])
                self.assertEqual([r["alternateName"] for r in article["subjectOf"]
                                  if r["url"] == url], [f"v{version}"])

    def test_registry_links_match_the_registered_paper_and_version(self):
        from html import escape
        root = Path(__file__).resolve().parents[2] / "docs/papers"
        expected = {"001": "2026-12-11-000028", "016": "2026-12-08-000054",
                    "017": "2026-12-13-000025",
                    "018": "2026-12-24-000098",
                    "019": "2026-12-24-000099",
                    "021": "2026-12-24-000100",
                    "022": "2026-12-24-000101",
                    "024": "2026-12-24-000103",
                    "025": "2026-12-24-000104",
                    "026": "2026-12-24-000105"}
        for paper, entry in expected.items():
            with self.subTest(paper=paper):
                url = f"https://palomar-registry.org/entry.html?id=PALOMAR-{entry}&version=1"
                source = (root / paper / "index.html").read_text(encoding="utf-8")
                article = json.loads(source.split('<script type="application/ld+json">')[1].split('</script>')[0])
                self.assertIn(url, [r["url"] for r in article["subjectOf"]])
                self.assertEqual(source.count(f'href="{escape(url)}"'), 1)
                self.assertEqual([n for n, rows in papers.RELATED_RECORDS.items()
                                  for row in rows if row["url"] == url], [paper])

    def test_nut_graph_data_match_their_papers(self):
        root = Path(__file__).resolve().parents[2] / "docs/papers"
        expected = {
            "006": {"https://houseofgraphs.org/graphs/58271": 57},
            "032": {"https://houseofgraphs.org/graphs/58301": 119,
                    papers.SITE + "papers/032/nut-graph-323.g6": 323},
        }
        for number, links in expected.items():
            source = (root / number / "index.html").read_text("utf-8")
            article = json.loads(source.split('<script type="application/ld+json">')[1].split('</script>')[0])
            visible = source.split('<section aria-labelledby="related-records">')[1].split('</section>')[0]
            records = [r for r in article["subjectOf"] if r["url"] in links]
            self.assertCountEqual((r["url"] for r in records), links)
            for record in records:
                url = record["url"]
                with self.subTest(url=url):
                    if url.startswith("https://houseofgraphs.org/"):
                        self.assertEqual(record["@type"], "WebPage")
                        self.assertNotIn("license", record)
                    else:
                        self.assertEqual(record["@type"], "Dataset")
                        self.assertEqual(record["distribution"]["contentUrl"], url)
                        self.assertEqual(record["creator"]["name"], "Troy Valiyaparampil")
                        self.assertEqual(record["license"], "https://creativecommons.org/licenses/by/4.0/")
                        self.assertIn(record["creator"]["name"], visible)
                        self.assertIn(f'href="{record["license"]}">CC BY 4.0</a>', visible)
                    self.assertIn(f'{links[url]}-vertex', record["name"])
                    self.assertIn(f'href="{url}">{record["name"]}</a>', visible)
                    description = record["description"].strip()
                    self.assertTrue(50 <= len(description) <= 5000)
                    self.assertIn(description, visible)
        data = (root / "032/nut-graph-323.g6").read_bytes()
        self.assertEqual(sha256(data).hexdigest(),
                         "a10ef3ed7c716e1948c1a34bec49088487b2990c4a46d873d3bea99961a7b2fd")

    def test_graph_download_stays_with_its_paper(self):
        for path in ("papers/006/nut-graph-323.g6", "papers/032/paper.pdf", "papers/032/../006/other.g6"):
            with self.subTest(path=path), patch.dict(papers.RELATED_RECORDS, {"032": [{"url": papers.SITE + path}]}):
                with self.assertRaisesRegex(ValueError, "graph download"):
                    pages.records_index({"032"})

    def test_complete_checkout_and_released_reader_routes(self):
        repo = Path(__file__).resolve().parents[2]
        problems = repo / "problems"
        listed = [match[2] for match in pages.ROW.findall((problems / "README.md").read_text("utf-8"))]
        present = [p.name for p in problems.glob("[0-9][0-9][0-9]-*") if p.is_dir()]
        self.assertTrue(listed)
        self.assertCountEqual(listed, present, "Use a complete checkout matching the numbered index")
        directory = repo / "docs" / "papers"
        live = {p.parent.name for p in directory.glob("[0-9]*/index.html")}
        linked = set(re.findall(r'href="papers/([0-9]+)/"', (repo / "docs/index.html").read_text("utf-8")))
        self.assertEqual(linked, live)
        self.assertTrue(live.issubset({slug[:3] for slug in listed}))
        for number in live:
            html = (directory / number / "index.html").read_text("utf-8")
            with self.subTest(number=number):
                self.assertNotRegex(html, r'/blob/main/problems/[^"]+/Statement\.lean')
                self.assertIn("Reader’s guide", html)
                self.assertIn("Prior work", html)
                self.assertIn("AI contributions", html)
                self.assertEqual(html.count("AI_DISCLOSURE.md"), 1)
                self.assertNotIn("This preprint has not undergone", html)
                self.assertIn("<summary>Verification history and axioms</summary>", html)
                if number == "017":
                    self.assertIn("nonnegative edge weights", html)
                    self.assertIn("zero-weight edges", html)
                for other in re.findall(r'href="\.\./(\d+)/"', html):
                    self.assertIn(other, live)

    def test_six_and_seven_point_articles_link_both_ways(self):
        root = Path(__file__).resolve().parents[2] / "docs/papers"
        for paper, neighbours in (("019", ["004", "028"]), ("028", ["019"])):
            html = (root / paper / "index.html").read_text(encoding="utf-8")
            for other in neighbours:
                with self.subTest(paper=paper, target=other):
                    self.assertEqual(html.count(f'href="../{other}/"'), 1)
        earlier = "six-point-reflections-v1.0.1"
        self.assertIn(f"/releases/download/{earlier}/{earlier}.pdf",
                      (root / "019/index.html").read_text(encoding="utf-8"))

    def test_interval_openings_and_related_games(self):
        root = Path(__file__).resolve().parents[2] / "docs/papers"
        current = (root / "035/index.html").read_text(encoding="utf-8")
        for other in ("005", "026", "034"):
            with self.subTest(number=other):
                page = (root / other / "index.html").read_text(encoding="utf-8")
                self.assertEqual(current.count(f'href="../{other}/"'), 1)
                self.assertEqual(page.count('href="../035/"'), 1)
        if "interval-chomp-openings-v1.0.0" in current.split("</header>")[0]:
            # Check the printed abstract separately from the subject guide and metadata.
            abstract = re.search(r'<section class="abstract".*?</section>', current, re.S)
            self.assertIsNotNone(abstract)
            for formula in ("[a, 2a−c]", "1 ≤ c &lt; a", "a ≥ 4c−3", "c/2−1", "a−1"):
                self.assertIn(formula, abstract.group())

    def test_prime_field_paper_links(self):
        root = Path(__file__).resolve().parents[2] / "docs/papers"
        for neighbour in ("003", "004", "019"):
            for paper, target in (("030", neighbour), (neighbour, "030")):
                with self.subTest(paper=paper, target=target):
                    page = (root / paper / "index.html").read_text(encoding="utf-8")
                    self.assertEqual(page.count(f'href="../{target}/"'), 1)

    def test_fifteen_block_formula_links(self):
        root = Path(__file__).resolve().parents[2] / "docs/papers"
        for neighbour in ("002", "022", "027"):
            for paper, target in (("031", neighbour), (neighbour, "031")):
                with self.subTest(paper=paper, target=target):
                    page = (root / paper / "index.html").read_text(encoding="utf-8")
                    self.assertEqual(page.count(f'href="../{target}/"'), 1)

    def test_candidate_does_not_replace_published_statements(self):
        repo = Path(__file__).resolve().parents[2]
        html = (repo / "docs/papers/020/index.html").read_text("utf-8")
        if "dihedral-two-coset-obstruction-v1.0.0" in html.split("</header>")[0]:
            self.assertIn("/blob/786e824b814710d905eff402fd6e34b39b2479a5/problems/"
                          "020-dihedral-two-coset-obstruction/Statement.lean", html)
            self.assertNotIn("dihedral-two-coset-obstruction-v2.0.0", html)

    def test_petersen_release_keeps_its_own_evidence(self):
        repo = Path(__file__).resolve().parents[2]
        html = (repo / "docs/papers/016/index.html").read_text("utf-8")
        if "petersen-gap-conjecture-v1.0.1" in html.split("</header>")[0]:
            self.assertIn("actions/runs/48826742639", html)
            self.assertIn("456b8f26b348783dac9dbcf77b61511c6d1fe72f", html)

    def test_chomp_matrix_covers_each_game_once(self):
        repo = Path(__file__).resolve().parents[2]
        workflow = (repo / ".github/workflows/interval-semigroup-chomp.yml").read_text("utf-8")
        inventory = repo / "problems/005-interval-semigroup-chomp/formal/theorem-contracts.json"
        groups = re.findall(r"games: '([^']+)'", workflow)
        assigned = ["Game" + pair.replace(",", "K") for group in groups for pair in group.split()]
        self.assertEqual(len(groups), 7)
        self.assertEqual(len(set(assigned)), 22)
        self.assertCountEqual(assigned, json.loads(inventory.read_bytes())["imports"])

    def test_missing_guide_or_prior_work_is_reported(self):
        for files in [{"README.md"}, {"solution/PRIORITY.md"}]:
            with self.assertRaisesRegex(ValueError, "reader guide"):
                papers.reading_links("021-example", "f" * 40, files)

    def test_reviewed_editorial_releases_reuse_their_exact_claim(self):
        for tag, previous in papers.EDITORIAL_PREDECESSORS.items():
            with self.subTest(tag=tag):
                expected = papers.RELEASE_CLAIMS.get(previous)
                if expected is None:
                    self.assertIsNotNone(papers.series_entry(papers.ROOT, previous))
                    expected = papers.release_claim(previous, "Previous index summary")
                    self.assertIn(expected, papers.RELEASE_CLAIMS.values())
                self.assertEqual(papers.release_claim(tag, "Index summary"), expected)

        chomp = "interval-chomp-counterexample-v"
        self.assertEqual(papers.EDITORIAL_PREDECESSORS[chomp + "1.0.3"], chomp + "1.0.2")
        self.assertEqual(papers.release_claim(chomp + "1.0.3", "Changed summary"),
                         papers.RELEASE_CLAIMS[chomp + "1.0.0"])
        self.assertIn("divisible by 48", papers.release_claim("two-row-latin-imbalance-v3.0.1", "Index summary"))
        self.assertEqual(papers.release_claim("two-row-latin-imbalance-v999.0.0", "A new $n$ bound"), "A new n bound")

    def test_joint_interval_audit(self):
        from catalogue_inputs import (INTERVAL_SOURCE, INTERVAL_STEPS, INTERVAL_WORKFLOW,
                                      has_tagged_audit, interval_attempt)
        from referee_evidence import MARKER, PROJECT, verified_attempt
        sha, workflow = INTERVAL_SOURCE, INTERVAL_WORKFLOW
        green = dict(status="completed", conclusion="success")
        run = dict(**green, id=52102413915, run_attempt=1, event="push", head_branch="main", head_sha=sha,
                   path=workflow, repository=dict(full_name=PROJECT), head_repository=dict(full_name=PROJECT))
        jobs = [dict(**green, id=i, name=name, head_sha=sha, run_id=52102413915, run_attempt=1,
                     steps=[dict(**green, name=step) for step in steps])
                for i, (name, steps) in enumerate(INTERVAL_STEPS.items(), 1)]
        self.assertTrue(interval_attempt(run, jobs))
        self.assertFalse(verified_attempt("035", sha, workflow, run, jobs))
        for field, value in (("head_sha", "f"*40), ("path", "other"), ("event", "pull_request"),
                             ("head_branch", "side"), ("repository", None), ("head_repository", None),
                             ("id", 2), ("run_attempt", 2), ("conclusion", "failure")):
            self.assertFalse(interval_attempt(dict(run, **{field: value}), jobs))
        for i, job in enumerate(jobs):
            self.assertFalse(interval_attempt(run, jobs[:i]+jobs[i+1:]))
            self.assertFalse(interval_attempt(run, jobs+[job]))
            for field, value in (("head_sha", "f"*40), ("run_id", 1), ("run_attempt", 2),
                                 ("conclusion", "skipped"), ("status", "pending")):
                damaged = deepcopy(jobs)
                damaged[i][field] = value
                self.assertFalse(interval_attempt(run, damaged))
            for j, step in enumerate(job["steps"]):
                for cut in ([], [step, step], [dict(step, conclusion="skipped")], [dict(step, name=MARKER)]):
                    damaged = deepcopy(jobs)
                    damaged[i]["steps"][j:j+1] = cut
                    self.assertFalse(interval_attempt(run, damaged))
        with patch("catalogue_inputs.subprocess.run", return_value=SimpleNamespace(
                returncode=0, stdout=MARKER.encode())):
            self.assertFalse(has_tagged_audit("unused", sha, workflow))

    def test_referee_badge_requires_complete_exact_sha_attempt(self):
        from referee_evidence import MARKER, PROJECT, required_jobs, verified_attempt
        sha = "f" * 40
        workflow = ".github/workflows/interval-semigroup-chomp.yml"
        run = dict(head_sha=sha, status="completed", conclusion="success", path=workflow,
                   event="push", head_repository={"full_name": PROJECT}, id=123)
        jobs = [dict(name=name, head_sha=sha, run_id=123, status="completed", conclusion="success",
                     steps=[{"name": MARKER, "conclusion": "success"}]) for name in required_jobs("005")]
        self.assertTrue(verified_attempt("005", sha, workflow, run, jobs))
        self.assertFalse(verified_attempt("005", sha, workflow, run, jobs[:-1]))
        self.assertFalse(verified_attempt("005", sha, workflow, run, [*jobs[:-1], jobs[0]]))
        self.assertFalse(verified_attempt("005", "e" * 40, workflow, run, jobs))
        self.assertFalse(verified_attempt("005", sha, workflow, dict(run, conclusion="failure"), jobs))
        old = deepcopy(jobs)
        old[0]["steps"].clear()
        self.assertFalse(verified_attempt("005", sha, workflow, run, old))
        old[0]["steps"] = [{"name": MARKER, "conclusion": "skipped"}]
        self.assertFalse(verified_attempt("005", sha, workflow, run, old))

    def test_main_receipt_checks_public_branch_and_local_ancestry(self):
        from referee_evidence import MARKER, PROJECT, main_receipt, required_jobs

        sha = "f" * 40
        workflow = ".github/workflows/example.yml"
        started = "2026-12-08T14:00:00Z"
        run = dict(head_sha=sha, status="completed", conclusion="success", path=workflow,
                   event="push", head_repository={"full_name": PROJECT}, id=123, run_attempt=2,
                   head_branch="main", run_started_at=started)
        jobs = [dict(name=name, head_sha=sha, run_id=123, status="completed", conclusion="success",
                     steps=[{"name": MARKER, "conclusion": "success"}]) for name in required_jobs("017")]
        inventory = json.dumps({"workflow_runs": [dict(run, head_branch="topic"), run]})
        proof = json.dumps({"jobs": jobs, "total_count": len(jobs)})
        git_responses = [SimpleNamespace(returncode=0), SimpleNamespace(returncode=0, stdout=MARKER.encode())]
        with patch("referee_evidence.fetch", side_effect=[inventory, proof]) as fetch, \
             patch("referee_evidence.subprocess.run", side_effect=git_responses) as git:
            self.assertEqual(main_receipt(Path("."), "017", "example.yml"),
                             (sha, f"https://github.com/{PROJECT}/actions/runs/123/attempts/2", started))
            self.assertTrue(fetch.call_args.args[0].endswith("/123/attempts/2/jobs?per_page=100"))
            self.assertEqual(git.call_count, 2)
        with patch("referee_evidence.fetch", return_value=inventory), \
             patch("referee_evidence.subprocess.run", return_value=SimpleNamespace(returncode=1)):
            self.assertIsNone(main_receipt(Path("."), "017", "example.yml"))

    def test_public_versions_and_dates(self):
        def record(tag, date, **flags):
            return dict({"tag_name": tag, "published_at": date, "draft": False, "prerelease": False}, **flags)

        old = record("alpha-v1.9.0", "2026-12-01")
        current = record("alpha-v1.10.0", "2026-10-01")
        latest = record("beta-v1.0.0", "2026-11-01")
        draft = record("alpha-v2.0.0", None, draft=True)
        preview = record("beta-v2.0.0", "2026-12-01", prerelease=True)
        self.assertEqual(pages.latest_versions([draft, old, preview, current, latest]), [latest, current])

    def test_draft_and_other_page_content_survive(self):
        old = "header\n" + pages.START + "\nold\n" + pages.END + "\nreview draft"
        new = pages.replace_block(old, "published")
        self.assertEqual(new, old.replace("\nold\n", "\npublished\n"))
        self.assertEqual(pages.replace_block(new, "published"), new)
        with self.assertRaises(ValueError):
            pages.replace_block(new + pages.START, "broken")

    def test_current_release_requires_a_real_uploaded_pdf(self):
        row = "| [017 · Example](017-example/README.md) | A & B | Public preprint |"
        release = {"tag_name": "example-v1.0.0", "assets": []}
        with patch("public_pages.subprocess.check_output", return_value=row), patch("public_pages.subprocess.run"):
            with self.assertRaisesRegex(ValueError, "PDF missing"):
                pages.catalogue(".", release)
            pdf = pages.PUBLIC + "/releases/download/example-v1.0.0/example-v1.0.0.pdf"
            release["assets"] = [{"state": "uploaded", "browser_download_url": pdf}]
            markdown, html = pages.blocks([pages.catalogue(".", release)])
            self.assertIn(pdf, markdown)
            self.assertIn("A &amp; B", html)
            self.assertIn('href="papers/017/"', html)
            self.assertIn('>Verification</a>', html)
            self.assertIn('>PDF</a>', html)
            self.assertIn('>Lean 4 source</a>', html)
            self.assertIn('>Release v1.0.0</a>', html)
            self.assertIn('href="papers/017/#citation">Cite</a>', html)
            self.assertEqual(html.count('<li>'), 5)
            self.assertNotIn('actions/workflows/', html)
            self.assertIn("/tree/example-v1.0.0/problems/017-example/formal", html)

    def test_zebra_walkthrough_uses_the_paper_revision(self):
        self.check_zebra_example("024", "six-row-zebra-paths", "walkthrough.html", "Walk through a path", "009")
        self.check_zebra_example("025", "seven-eight-zebra-paths", "choices.html", "Try the 30 column choices", "024")

    def check_zebra_example(self, number, slug, name, label, prior):
        folder = number + "-" + slug
        tag = slug + "-v1.0.0"
        revision = "b" * 40
        pdf, walkthrough = b"%PDF-example", b"<!doctype html>\n<title>Tagged path</title>\n"
        url = f"{pages.PUBLIC}/releases/download/{tag}/{tag}.pdf"
        release = dict(tag_name=tag, published_at="2026-12-13T20:00:00Z", assets=[
            dict(browser_download_url=url, state="uploaded", digest="sha256:" + sha256(pdf).hexdigest())])
        entry = (number, "", "Zebra paths.", "1.0.0", url, f"{pages.PUBLIC}/tree/{tag}/problems/{folder}/formal",
                 f"{pages.PUBLIC}/releases/tag/{tag}")
        tex = br"\date{13 December 2026}\begin{abstract}Zebra paths.\end{abstract}"
        cff = b'title: "Zebra paths"\nauthors:\n  - family-names: Example\n    given-names: Alice\n'
        paths = f"GUIDE.md\nPRIORITY.md\nStatement.lean\npaths/{name}\n".encode()
        with patch.object(papers, "git", side_effect=[tex, cff, pdf, revision.encode(), paths, walkthrough]) as git, \
             patch.object(papers, "validated_edition", return_value=None), \
             patch.object(papers, "main_receipt", return_value=None), \
             patch.object(papers, "referee_receipt", return_value=None):
            generated = papers.build_paper(Path("."), entry, release)
        git.assert_any_call(Path("."), "show", f"{revision}:problems/{folder}/paths/{name}")
        directory = Path("docs/papers") / number
        self.assertEqual(generated[directory / name], walkthrough)
        html = generated[directory / "index.html"].decode()
        self.assertIn(f'href="{name}">{label}</a>', html.split("</header>")[0])
        self.assertIn(f'href="../{prior}/"', html)

    def test_paper_landing_and_immutable_pdf_are_checked_together(self):
        tag = "example-v1.0.0"
        pdf = b"%PDF-example"
        url = f"{pages.PUBLIC}/releases/download/{tag}/{tag}.pdf"
        release = {
            "tag_name": tag,
            "published_at": "2026-12-02T04:00:00Z",
            "assets": [{
                "browser_download_url": url,
                "state": "uploaded",
                "digest": "sha256:" + sha256(pdf).hexdigest(),
            }],
        }
        cff = 'title: "A & B"\nauthors:\n  - family-names: Example\n    given-names: Alice\n'
        tex = r"\date{30 November 2026}\begin{abstract}First sentence. $x\ge1$ and $y<2$.\end{abstract}"
        proof = f"{pages.PUBLIC}/tree/{tag}/problems/017-example/formal"
        release_page = f"{pages.PUBLIC}/releases/tag/{tag}"
        entry = ("017", "", "A < B.", "1.0.0", url, proof, release_page)
        audit = ("a" * 40, "https://github.com/troytsv/project-lemma/actions/runs/123/attempts/1",
                 "2026-12-03T05:00:00Z")
        legacy = b"README.md\nsolution/PRIORITY.md\nformal/theorem-contracts.json\n"
        with patch.object(papers, "git", side_effect=[tex.encode(), cff.encode(), pdf,
                                                       b"abcdef0123456789", legacy, b"", legacy]), \
             patch.object(papers, "main_receipt", return_value=audit):
            generated = papers.build_paper(Path("."), entry, release)
        directory = Path("docs/papers/017")
        html = generated[directory / "index.html"].decode()
        self.assertNotIn('href="proof-map.pdf"', html)
        self.assertNotIn('href="walkthrough.html"', html)
        self.assertNotIn(directory / "walkthrough.html", generated)
        self.assertEqual(generated[directory / "paper.pdf"], pdf)
        self.assertEqual(generated[directory / "source.txt"], b"===== paper.tex =====\n" + tex.encode()
                         + b"\n\n===== End of source =====\n")
        self.assertIn('href="source.txt">LaTeX</a>', html)
        self.assertIn('name="citation_title" content="A &amp; B"', html)
        self.assertIn('name="citation_publication_date" content="2026/11/30"', html)
        self.assertIn('name="citation_online_date" content="2026/12/02"', html)
        self.assertIn('"datePublished": "2026-11-30"', html)
        self.assertNotIn('orcid.org', html)
        self.assertIn('date = {2026-11-30}', generated[directory / "citation.bib"].decode())
        self.assertIn('datetime="2026-11-30"', html)
        self.assertIn('First sentence. x ≥ 1 and y&lt;2.', html)
        self.assertIn('A &lt; B.', html)
        self.assertIn('actions/workflows/example.yml?query=branch%3Amain', html)
        self.assertIn('Formal verification (Lean 4)', html)
        self.assertIn('<summary>Verification history and axioms</summary>', html)
        self.assertIn('Classical.choice', html)
        self.assertIn('Passed on <code>main</code>', html)
        self.assertIn(audit[1], html)
        self.assertIn('ran later on <code>main</code>', html)
        self.assertNotIn('referee', html.lower())
        self.assertIn('blob/abcdef0123456789/problems/017-example/formal/theorem-contracts.json', html)
        self.assertIn(f'blob/{tag}/problems/017-example/CITATION.cff', html)
        self.assertIn(f'content="{papers.SITE}papers/017/paper.pdf"', html)
        self.assertIn('name="citation_technical_report_institution" content="Project Lemma"', html)
        self.assertIn('name="citation_technical_report_number" content="017"', html)
        canonical = f'<link rel="canonical" href="{papers.SITE}papers/017/">'
        self.assertIn(canonical, html)
        later = release_page.replace("v1.0.0", "v2.0.0")
        next_release = dict(release, tag_name="example-v2.0.0")
        next_entry = (*entry[:3], "2.0.0", url, proof, later)
        with patch.object(papers, "git", side_effect=[tex.encode(), cff.encode(), pdf,
                                                       b"abcdef0123456789", legacy + b"Statement.lean\n", b""]), \
             patch.object(papers, "main_receipt", return_value=None):
            next_pages = papers.build_paper(Path("."), next_entry, next_release)
        self.assertEqual(generated.keys(), next_pages.keys())
        self.assertIn(canonical, next_pages[directory / "index.html"].decode())
        updated = next_pages[directory / "index.html"].decode()
        self.assertIn(later, updated)
        self.assertIn('blob/abcdef0123456789/problems/017-example/Statement.lean', updated)
        self.assertNotIn('blob/main/problems/017-example/Statement.lean', updated)
        self.assertIn('blob/abcdef0123456789/problems/017-example/README.md', updated)
        self.assertIn("AI contributions", updated)
        self.assertNotIn('ran later on <code>main</code>', next_pages[directory / "index.html"].decode())
        self.assertEqual(pages.sitemap([entry]), pages.sitemap([next_entry]))
        with self.assertRaisesRegex(ValueError, "same canonical"):
            pages.sitemap([entry, next_entry])
        with patch.object(papers, "git", side_effect=[tex.encode(), cff.encode(), b"%PDF-altered"]):
            with self.assertRaisesRegex(ValueError, "differs from uploaded"):
                papers.build_paper(Path("."), entry, release)

    def test_referee_sources_keep_001_and_002_workflows_and_evidence_distinct(self):
        from referee_statements import ROOT, check_statement
        self.assertIn("/actions/workflows/mills-14.yml?", papers.workflow_url("mills-14-v1.0.0"))
        folder = "002-cover-40-12-2"
        statement, _, claims = check_statement(ROOT / "problems" / folder)
        self.assertEqual(statement, ROOT / "docs/papers/002/Statement.lean")
        self.assertGreater(len(claims), 0)
        record, evidence = papers.verification_urls(ROOT, folder, "2.0.0", "f" * 40)
        self.assertTrue(record.endswith("/PUBLICATION.md"))
        self.assertTrue(evidence.endswith("/hosted-exact-source-receipt.json"))
        html = papers.render_paper(
            title="Example", authors=["Example Author"], date="2026-12-02", published="2026-12-02",
            abstract=["Abstract"], claim="Claim", canonical=papers.SITE + "papers/002/",
            pdf_name="paper.pdf", release="release", proof="proof", folder=folder,
            tag="cover-40-12-2-v2.0.0", version="2.0.0", revision="f" * 40,
            record=record, evidence=evidence, receipt=None, has_interface=False,
            related_records=[{"@type": "CreativeWork", "name": "Example & data", "url": "https://example.org/data"}],
        )
        self.assertIn('href="proof-map.pdf"', html)
        self.assertIn('href="Statement.lean"', html)
        self.assertIn('actions/workflows/cover-40-12-2.yml?query=branch%3Amain', html)
        self.assertIn(evidence, html)
        self.assertIn('checked all 42 theorem contracts', html)
        self.assertNotIn('Passed on <code>main</code>', html)
        self.assertNotIn('zero <code>sorry</code>', html)
        self.assertIn('<a href="https://example.org/data">Example &amp; data</a>', html)
        self.assertIn('"subjectOf": [', html)

    def test_promoted_draft_must_leave_the_drafts_section(self):
        html = '<article id="problem-002">Public</article><section><article id="problem-002">Draft</article></section>'
        with self.assertRaisesRegex(ValueError, "Duplicate problem-002"):
            pages.ProblemAnchors().feed(html)


if __name__ == "__main__":
    unittest.main()
