# Publishing the research site

[Production](https://world.stonezhang.com/) · [Workflow](../../.github/workflows/research-site.yml) · [Project](../../README.md)

The public domain serves static assets from a Cloudflare Worker. GitHub Pages builds a separate copy. A successful Pages job alone does not confirm the public domain has changed.

## One-time setup

In Cloudflare, select the existing Worker serving `world.stonezhang.com`. Under **Settings → Builds**, use the external CI/CD option to create an API token limited to this Worker. In the repository, open **Settings → Secrets and variables → Actions**. Add two repository secrets, `CLOUDFLARE_API_TOKEN` and `CLOUDFLARE_ACCOUNT_ID`. Use the account ID from the same Cloudflare account. Keep the token out of git, issues, chat and workflow logs.

Choose **Actions → Publish research site → Run workflow** on `main`. Check that the production and public verification steps both ran. Until both secrets are present the summary reports a dry run. Use only one production publisher to avoid competing deployments. This workflow does not require a second connection via Workers Builds.

## Routine updates

Commit the web sources in `site/` and the compiled PDFs with their LaTeX sources in `paper/`. The build stages the committed PDFs. It does not run LaTeX. Pull requests check the site, relative file links and Wrangler bundle without publishing. On a push to `main`, the same checks precede deployment. The last step compares the public overview PDF with the checked file byte for byte. The original monograph address remains available for earlier citations.

For an urgent rollback use the Worker's deployment history, then revert the corresponding change in git so that the next push preserves the correction. The Worker identifier in [wrangler.toml](wrangler.toml) selects the existing service. Changing the public title does not require renaming the service.
