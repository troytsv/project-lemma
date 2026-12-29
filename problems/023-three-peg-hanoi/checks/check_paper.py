"""Read the five-page candidate using two independent PDF libraries."""
import re,hashlib,sys,unicodedata
from pathlib import Path
from importlib.metadata import version
import pypdf,pypdfium2
sys.stdout.reconfigure(encoding="utf-8")
root=Path(__file__).resolve().parent
pdf=Path(sys.argv[1]) if len(sys.argv)>1 else root.parent/'paper/paper.pdf'
if len(sys.argv)>3: raise ValueError("usage: check_paper.py [PDF [directory for extracted text]]")
if not __debug__: raise RuntimeError("assertions required")
print(hashlib.sha256(pdf.read_bytes()).hexdigest(),pdf.name)
def check(key,pages):
    assert len(pages)==5
    text='\n\n'.join(p.strip() for p in pages)+'\n'
    if len(sys.argv)>2:
        saved=Path(sys.argv[2])/('reader-'+key+'.txt')
        if saved.is_file():
            assert saved.read_bytes()==text.encode(),saved
        else:
            with saved.open('xb') as f: f.write(text.encode())
    for i,page in enumerate(pages):
        print(i+1,len(page),page[:45].strip())
    assert '\ufffd' not in text
    def norm(s):
        return re.sub(r'[\s\-]+','',unicodedata.normalize('NFKC',s).lower())
    checks=[
      [
        "Troy Valiyaparampil",
        "91A46",
        "Two-player Tower of Hanoi with compulsory moves on three pegs",
        "Normal play",
        "first player wins with one disk",
        "second wins with two through four",
        "drawn with five or more",
        "four moves with two disks and six moves with three or more",
        "All ties are allowed",
        "any peg after disk 1 has moved wins",
        "a maximal sequence",
        "before the switch as the first board",
        "can force a win exactly for n = 1",
        "second exactly for 2 ≤ n ≤ 4",
        "For n ≥ 5 each player can prevent a loss",
        "common infinite play",
        "leaves later switches implicit",
        "forbidding immediate reuse of a disk",
      ],
      [
        "With one disk the first move wins",
        "four-move win for the second player",
        "v3 example, p. 15",
        "221",
        "Disk 3 to peg 3 13 12 23 13 333",
        "Disk 1 to peg 1 12 23 13 23 13 12 111",
        "From 133 the last move must be 13",
        "The printed 12 would fail",
        "123 and 131",
        "231",
        "board after the switch",
        "For n ≥ 2",
        "if and only if d ≥ 4 for n = 2, or d ≥ 6 for n ≥ 3",
        "12 13 13 12",
        "12 13 23 23 13 12",
        "disk 3 could move on turn four",
        "To delay, open with 12",
        "321",
        "331",
        "next chance is turn six",
      ],
      [
        "Every unfinished position reachable from the opening has a legal move",
        "Keep all priority moves",
        "Read only marks from earlier rounds",
        "Positions 3 9 59 215 689",
        "Moves 2 10 76 298 970",
        "W1 L4 L10 L20 unmarked",
        "six positions",
        "at least one listed successor",
        "all successors on an opposing turn",
        "Undo that trial",
        "440 pairs on 317 positions",
        "239 choices",
        "201 opposing turns",
        "including terminal cases",
      ],
      [
        "Before the return",
        "After the return",
        "aaaab with visited pegs c,b",
        "Move disk 5 from c to b",
        "no exposed disk or empty peg",
        "the return must start a new run",
        "the return would repeat a board",
        "protected position for either role",
        "does not settle the game on more pegs",
      ],
      [
        "11112",
        "21112",
        "31112",
        "7 Opponent Check row 151 Check row 296",
        "8 Protected player Choose row 150 Unneeded",
        "EC5.manuscript",
        "EC5.HistorySpec.fastest",
        "both directions for every deadline",
        "all first-player choices",
        "27 modules",
        "27 exact statements",
        "propext",
        "Classical.choice",
        "Quot.sound",
        "OpenAI Codex",
        "source archive",
        "formal/verify.py",
        "975 positions",
        "we could not compare the full journal text",
        "make no claim of historical priority",
        "arXiv:1503.03345v3 (30 August 2017)",
        "HAL tel-03591071v1",
        "Chappelon",
        "10.1007/s00182-017-0608-4",
        "https://github.com/troytsv/project-lemma/releases/tag/three-peg-hanoi-v1.0.0",
      ],
    ]
    for n,page in enumerate(pages,1):
        for cue in ['Project Lemma 023','29 December 2026','Version 1.0.0']:
            assert norm(cue) in norm(page),(key,n,cue)
    for n,(page,need) in enumerate(zip(pages,checks),1):
        for phrase in need: assert norm(phrase) in norm(page),(key,n,phrase)
    print(key,'passed',sum(map(len,checks))+3*len(pages),'page-specific checks')
print('pypdf',version('pypdf'))
physical=pypdf.PdfReader(pdf)
assert physical.metadata.author=='Troy Valiyaparampil'
assert physical.metadata.title=='Two-player Tower of Hanoi with compulsory moves on three pegs'
uris={str(obj['/A']['/URI']) for page in physical.pages for ref in page.get('/Annots', [])
      if (obj:=ref.get_object()).get('/A',{}).get('/URI')}
assert uris=={'https://github.com/troytsv/project-lemma/releases/tag/three-peg-hanoi-v1.0.0','https://arxiv.org/abs/1503.03345v3','https://doi.org/10.1007/s00182-017-0608-4',
              'https://arxiv.org/pdf/1503.03345v3#page=14','https://arxiv.org/pdf/1503.03345v3#page=15',
              'https://hal.science/tel-03591071v1/file/HDR.pdf#page=149'},uris
check('primary',[p.extract_text() for p in physical.pages])
print('pypdfium2',version('pypdfium2'))
with pypdfium2.PdfDocument(pdf) as doc:
    check('secondary',[p.get_textpage().get_text_bounded().replace('\r\n','\n') for p in doc])
